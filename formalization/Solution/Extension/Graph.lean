module
public import Solution.Extension.Box
public import Solution.Limits.Healthy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The full graph and every competing equilibrium on the same fluctuation ball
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

theorem SameValues.eq_stationary (h : SameValues p R 0 (pt u₀ v₀)) (n : ℕ) :
    Elliptic (viaReaction p R) n u₀ v₀ ↔ Elliptic p n u₀ v₀ := h.elliptic n

theorem SameValues.velocity (h : SameValues p R 0 (pt (surface k a v₀) v₀)) :
    F (viaReaction p R) k a v₀ = F p k a v₀ :=
  congrFun h.modes.1 0

namespace CommonRange
variable (h : CommonRange p R K A V E₀ d Y₀)
include h

theorem surface_values (hg : SectionGraph (viaReaction p R) Y₀ n d k)
    (hv : InBranch d k v₀) (hp : P n v₀ = v₀) (ha : |a| < d.A) :
    SameValues p R 0 (pt (surface k a v₀) v₀) := by
  have hw := hv.tail hp
  have hj := ((hg.2.2.2.2.2.2.2.1 _ hw).2.2 a ha).2.2.2.2 _ hv.1
  have hy := hj.2.2.2.2.1
  have he := h.fields ha hv.1 hw.2 hy
  rw [vOf_decompose] at he
  exact he

theorem graph (hg : SectionGraph (viaReaction p R) Y₀ n d k) :
    SectionGraph p Y₀ n d k := by
  obtain ⟨hc,hC,hρ,hu,hH,hb,hz,hg',hi,hf,hk,hw⟩ := hg
  refine ⟨hc,hC,hρ,by rw [← h.base]; exact hu,hH,hb,hz,fun z hz => ?_,hi,
    fun v hp hv => ?_,by rw [← h.base]; exact hk,hw⟩
  · obtain ⟨ha,he,hm⟩ := hg' z hz
    refine ⟨ha,he,fun a ha => ?_⟩
    obtain ⟨hB,hv,hd,hq,hj⟩ := hm a ha
    refine ⟨hB,hv,hd,hq,fun v hv => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hh⟩ := hj v hv
    have hv' : SameValues p R 0 (pt (surface k a (vOf v z)) (vOf v z)) :=
      h.fields ha hv hz.2 h₅
    refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,hv'.regular_of h₇,by rw [← hv'.velocity]; exact h₈,
      fun j hj => ?_,fun w hw h₀ he => ?_⟩
    · rw [← hv'.velocity,← hv'.fast_eq]
      exact h₉ _ hj
    · have hx := h.fields ha hv hz.2 hw
      rw [Q,P_one,h₀,add_sub_cancel] at hx
      exact hh w hw h₀ ((hx.eq_stationary n).mpr he)
  · obtain ⟨ha,he,hd⟩ := hf v hp hv
    have hg'' : SectionGraph (viaReaction p R) Y₀ n d k :=
      ⟨hc,hC,hρ,hu,hH,hb,hz,hg',hi,hf,hk,hw⟩
    refine ⟨ha,((h.surface_values hg'' hv hp ha).eq_stationary n).mp he,?_⟩
    have heq : (fun t => F p k t v) =ᶠ[𝓝 (aMinus k v)]
        (fun t => F (viaReaction p R) k t v) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with t ht
      exact (h.surface_values hg'' hv hp ht).velocity.symm
    rw [heq.deriv_eq]
    exact hd

end CommonRange

end FoldManifolds

