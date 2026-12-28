module
public import Solution.Relaxation.Approximate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform force comparison between the physical and reduced equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem erase_e (hw : w ∈ fieldRegion K b e) : w ∈ fieldRegion K b 0 :=
  ⟨hw.1,hw.2.1,by simpa using h.budget.1.le⟩

theorem parameter_pair (hf : ScalarBudget (l+1) b C F) (he : e ∈ Icc 0 p.b)
    (hw : w ∈ fieldRegion K b e) (hw' : w' ∈ fieldRegion K b 0) :
    ‖composeX p F e w-composeX p F 0 w'‖ ≤
      compositionBound p b C l*e + compositionLip p b C l*‖w-w'‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (composeX p F 0 w) _).trans
    (add_le_add (h.parameter_bound hf (h.erase_e hw) he) (h.strong_lip hf (h.erase_e hw) hw'))

theorem slow_comparison (he : e ∈ Icc 0 p.b)
    (hw : w ∈ fieldRegion K b e) (hw' : w' ∈ fieldRegion K b 0) (n : ℕ) :
    ‖slowInput p n e w-slowInput p n 0 w'‖ ≤
      compositionBound p b C l*e + compositionLip p b C l*‖w-w'‖ := by
  rw [slowInput,slowInput,add_sub_add_left_eq_sub,waveForce,waveForce,← Q_sub,← P_sub]
  exact (norm_Q_le _).trans ((norm_P_le _ _).trans
    (h.parameter_pair h.budget.scalar.2 he hw hw'))

theorem fast_comparison (hs : Sections p) (he : e ∈ Icc 0 p.b)
    (hw : w ∈ fieldRegion K b e) (hw' : w' ∈ fieldRegion K b 0)
    (hn : P n w.fst = w.fst) (hn' : P n w'.fst = w'.fst)
    (ht : StripGain p l b C D₀ c) (hx : ‖w-rootState p‖ ≤ D₀) (hx' : ‖w'-rootState p‖ ≤ D₀) :
    ‖(fastInput p n e w + (-pb p) • w.fst) -
      (fastInput p n 0 w' + (-pb p) • w'.fst)‖ ≤
    compositionBound p b C l*e + ((-pb p)/2*‖w.fst-w'.fst‖ + compositionLip p b C l*‖w.snd-w'.snd‖) := by
  have hb := h.flat_region (by simpa using h.entry.le : |(0:ℝ)| ≤ p.b)
    ((le_max_left _ _).trans hs.2.2.1.le) ((abs_of_pos hs.1).trans_le (by linarith [hs.1]))
  have hi := h.linearize_pair hb (h.erase_e hw) hw' hx hx'
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩
  rw [lower_self,lower_self,lower_self,hs.entry_derivatives.1] at hi
  have hm := (mul_le_mul_of_nonneg_right
    (show partialCost p l b C ≤ slopeCost p l b C from le_add_of_nonneg_right h.budget.2.1.le)
    ((norm_nonneg _).trans hx)).trans ht.margin
  rw [add_sub_add_comm,← smul_sub,neg_smul,← sub_eq_add_neg,fastInput,fastInput,← P_sub,
    show pb p • (w.fst-w'.fst) = P n (pb p • (w.fst-w'.fst)) by
      rw [← projectionCL_apply,map_smul,projectionCL_apply,P_sub,hn,hn'],← P_sub]
  refine (norm_P_le _ _).trans ?_
  rw [show composeX p p.R.f e w - composeX p p.R.f 0 w' - pb p • (w.fst-w'.fst) =
      (composeX p p.R.f e w - composeX p p.R.f 0 w) +
      (composeX p p.R.f 0 w - composeX p p.R.f 0 w' - pb p • (w.fst-w'.fst)) by abel]
  exact (norm_add_le _ _).trans (add_le_add (h.parameter_bound h.budget.scalar.1 (h.erase_e hw) he)
    (hi.trans (add_le_add (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) le_rfl)))

end ForceJets


end FoldManifolds

