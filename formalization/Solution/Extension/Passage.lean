module
public import Solution.Extension.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer at the fixed-label exit and the moving-label true stop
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

theorem active (he : e ∈ Ioc 0 E₀) (ht : t ∈ stepInterval p e)
    (ha : ‖w.fst‖ < p.d) (hv : ‖Q w.snd‖ < p.d)
    (hb : bMean w = clock p e t) : SameValues p R e w := by
  have hz : bMean (w - meanPath p e t) = 0 := by simp [bMean,meanPath] at hb ⊢; exact sub_eq_zero.mpr hb
  have hs := h.same hr he ht hz
  rwa [cutPoint_restore hr.cutoff hr.radius ha.le hv.le hb] at hs

theorem active_chart (he : e ∈ Ioc 0 E₀) (hp : LocalPassage (viaReaction p R) n e c m)
    (hx : x₀ ∈ domain p n m.τ) : SameValues p R e (m.ψ x₀) := by
  obtain ⟨hu,hv,hm,ht,hs,_⟩ := hp.2.2.2.2 x₀ hx
  have hh : x₀.fst ≤ horizon p e := hs.2.1.trans ht.le
  apply h.active hr he (observation_mem hr.order hr.entry he.1 ⟨hx.2.1,hh⟩) hu hv
  have hz := (hm.2.2.2.fluc (left_mem_Icc.mpr hh)).2
  change bMean (orbit m x₀ x₀.fst - meanPath p e x₀.fst) = 0 at hz
  rw [hm.orbit_start] at hz
  simpa [bMean,meanPath,sub_eq_zero] using hz

theorem speeds (he : e ∈ Ioc 0 E₀) (hp : LocalPassage (viaReaction p R) n e c m)
    (hx : x₀ ∈ domain p n m.τ) (hs : Speeds (viaReaction p R) n e c m.ψ x₀) :
    Speeds p n e c m.ψ x₀ :=
  ⟨hs.1,hs.2.1,hs.2.2.trans_eq (congrFun (h.active_chart hr he hp hx).modes.1 0)⟩

theorem stop (he : e ∈ Ioc 0 E₀) (hp : LocalPassage (viaReaction p R) n e c m)
    (hx : x₀ ∈ domain p n m.τ) : Stop p n e x₀.fst (m.stop x₀) (orbit m x₀) := by
  obtain ⟨_,_,hm,ht,hs,hc,_⟩ := hp.2.2.2.2 x₀ hx
  refine (h.propagates hr he hx.2.1 hm).stop hr.order hr.length he.1.le
    hr.cutoff hr.radius ht.le hs.2 (fun _ ht => ?_)
  have hh := hp.2.2.2.2 _ (hc ht)
  exact ⟨hh.1.le,hh.2.1.le⟩

theorem invariant (he : e ∈ Ioc 0 E₀) (hp : LocalPassage (viaReaction p R) n e c m) :
    Invariant p n e (manifold p n m) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,_,hm,_,hs,hc,_⟩ := hp.2.2.2.2 x hx
  refine ⟨m.stop x-x.fst,fun t => orbit m x (t+x.fst),?_,
    (h.stop hr he hp hx).restart hr.order hr.length he.1.le
      (left_mem_Icc.mpr hs.2.1),fun t ht => ?_⟩
  · dsimp only; rw [zero_add,hm.orbit_start]
  · exact mem_image_of_mem _ (hc (show t+x.fst ∈ Icc x.fst (m.stop x) from
      ⟨le_add_of_nonneg_left ht.1,le_sub_iff_add_le.mp ht.2⟩))

theorem passage (he : e ∈ Ioc 0 E₀) (hp : LocalPassage (viaReaction p R) n e c m) :
    LocalPassage p n e c m := by
  refine ⟨hp.1,h.invariant hr he hp,hp.2.2.1,fun w hw => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hp.2.2.2.1 w hw
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h.speeds hr he hp ⟨hw,h₃.le,le_rfl⟩ h₇,h₈⟩
  · obtain ⟨hu,hv,hm,ht,hs,hc,hf⟩ := hp.2.2.2.2 x hx
    exact ⟨hu,hv,h.propagates hr he hx.2.1 hm,ht,h.stop hr he hp hx,hc,
      h.speeds hr he hp (hc (right_mem_Icc.mpr hs.2.1)) hf⟩

end RangeExtension

end FoldManifolds
