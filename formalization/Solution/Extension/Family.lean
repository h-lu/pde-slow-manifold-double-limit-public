module
public import Solution.Extension.Tracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Returning the same passage family, construction and envelope to the original member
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

theorem homogeneous (hs : SectionBox p A V L b) (he : e ∈ Ioc 0 E₀)
    (hu : entryRoot (viaReaction p R) e = entryRoot p e)
    (hh : Homogeneous (viaReaction p R) e C (past p e) t P₀)
    (hi : ∀ s ∈ Icc (past p e) t, |P₀ s| ≤ p.d) :
    Homogeneous p e C (past p e) t P₀ := by
  have ha : ai (viaReaction p R) e = ai p e := by unfold ai; rw [hu]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hh
  rw [hu] at h₁
  rw [ha,h.base hr hs] at h₂
  rw [ha] at h₃
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun s hs => ?_⟩
  have ht := observation_mem hr.order hr.entry he.1 (τ := t) ⟨h₅.le,h₆.le⟩
  rw [← h.homogeneous_reaction hr he ⟨hs.1,hs.2.trans ht.2⟩ (hi s hs)]
  exact h₇ s hs

theorem family (hs : SectionBox p A V L b) (he : S.ε₀ ≤ E₀)
    (hu : ∀ e ∈ Ioc 0 S.ε₀, entryRoot (viaReaction p R) e = entryRoot p e)
    (hi : ∀ e ∈ Ioc 0 S.ε₀, ∀ s ∈ Icc (past p e) (S.endA e), |S.A e s| ≤ p.d)
    (hc : SectionCore p K S) (hp : PassageFamily (viaReaction p R) K S) :
    PassageFamily p K S := by
  have hh : Ioc 0 S.ε₀ ⊆ Ioc 0 E₀ := Ioc_subset_Ioc_right he
  obtain ⟨⟨_,hg,C,hC,hj⟩,⟨a,ha,D,hD,hg'⟩,hf⟩ := hp
  refine ⟨⟨hc,h.envelope hr he hg,C,hC,fun e he => ?_⟩,
    ⟨a,ha,D,hD,fun e he n => ⟨h.passage hr (hh he) (hg' e he n).1,(hg' e he n).2⟩⟩,hf⟩
  obtain ⟨h₁,h₂⟩ := hj e he
  exact ⟨h.homogeneous hr hs (hh he) (hu e he) h₁ (hi e he),
    fun n => ⟨(h₂ n).1,h.construction hr hs (hh he) (h₂ n).2⟩⟩

omit hr in
theorem sufficient (hs : Sufficient (viaReaction p R) S) : Sufficient p S := by
  obtain ⟨C,hC,hc⟩ := hs
  refine ⟨C,hC,fun r hr => ⟨(hc r hr).1,fun ε N hj hx => (hc r hr).2 ε N hj ?_⟩⟩
  rcases hx with h₁|⟨hg,h₂⟩
  · exact .inl h₁
  · exact .inr ⟨(h.slow_fix (by rw [hg]; exact contDiff_const)).trans hg,h₂⟩

omit hr in
theorem enlarged (he : p.R.f = (quadratic 2).f)
    (hh : R.f = (quadratic 2).f → Enlarged (viaReaction p R) K S) :
    Enlarged p K S := by
  have hf := h.fast_fix (by rw [he]; unfold quadratic; dsimp only; fun_prop)
  obtain ⟨a,ha,δ,hδ,hi⟩ := hh (hf.trans he)
  refine ⟨a,ha,δ,hδ,fun e he => ?_⟩
  obtain ⟨t,ht,hf',hj⟩ := hi e he
  refine ⟨t,ht,hf',fun s hs => ?_⟩
  rw [← hf]
  exact hj _ hs

end RangeExtension

end FoldManifolds

