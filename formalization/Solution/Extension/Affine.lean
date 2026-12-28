module
public import Solution.Extension.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality of the local affine alternative and the entrance exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
variable {Y₀ : ℝ} {u₀ v₀ y₀ : X} {h₀ : FrozenPlan p K}
namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
include h hr

theorem patch (hs : SectionBox p A V L b) :
    ∃ η > 0, ∀ r ≤ η, AffinePatch (viaReaction p R) r ↔ AffinePatch p r := by
  have hu := sub_pos.mpr ((le_max_left _ _).trans_lt hs.upper)
  have hv := sub_pos.mpr hs.vertical
  refine ⟨_,lt_min hu hv,fun r hr' => ?_⟩
  have hu' : r ≤ A - |ub p| := hr'.trans (min_le_left _ _)
  have hv' : r ≤ V - p.b := hr'.trans (min_le_right _ _)
  have hd (u v : ℝ) (ha : |u-ub p| < r) (hb : |v-p.b| < r) :
      iteratedDeriv 2 (fun z => R.f (u,z,0)) v =
      iteratedDeriv 2 (fun z => p.R.f (u,z,0)) v := by
    have h₁ : |u| ≤ A := by
      linarith only [ha,hu',show |u| ≤ |u-ub p|+|ub p| by simpa using abs_add_le (u-ub p) (ub p)]
    have h₂ : |v| < V := by
      have hh := abs_add_le (v-p.b) p.b
      rw [sub_add_cancel,abs_of_pos hr.entry] at hh
      linarith
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h₂)] with z hz
    exact (h.frozen.values u h₁ z hz.le).1
  unfold AffinePatch
  rw [h.base hr hs]
  exact ⟨fun hg u v ha hb => (hd u v ha hb).symm.trans (hg _ _ ha hb),
    fun hg u v ha hb => (hd u v ha hb).trans (hg _ _ ha hb)⟩

theorem affine (hs : SectionBox p A V L b) : Affine (viaReaction p R) ↔ Affine p := by
  obtain ⟨η,hη,ht⟩ := h.patch hr hs
  constructor
  · rintro ⟨r,hr,hp⟩
    exact ⟨_,lt_min hr hη,(ht _ (min_le_right r _)).mp fun u v hu hv =>
      hp _ _ (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))⟩
  · rintro ⟨r,hr,hp⟩
    exact ⟨_,lt_min hr hη,(ht _ (min_le_right r _)).mpr fun u v hu hv =>
      hp _ _ (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))⟩

theorem delay_eq (hs : SectionBox p A V L b) : delay (viaReaction p R) = delay p := by
  funext e
  unfold delay exponent βh
  simp only [h.affine hr hs]

theorem partB (hs : SectionBox p A V L b) (hb : PartB (viaReaction p R) S) : PartB p S := by
  refine ⟨hb.1,fun s hι => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb.2 s hι
  refine ⟨?_,h₂⟩
  unfold Rates at h₁
  rw [h.delay_eq hr hs] at h₁
  exact h₁

end RangeExtension

end FoldManifolds
