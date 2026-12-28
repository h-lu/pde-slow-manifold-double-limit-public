module
public import Solution.Relaxation.Forcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption of relaxation and parameter errors in a common strip estimate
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

def linearError (p : Data) (l : ℕ) (b C D₁ : ℝ) :=
  Real.sqrt (relaxCost (-pb p))*relaxAmount p l b C D₁

def stripError (p : Data) (l : ℕ) (b C D₁ : ℝ) :=
  compositionBound p b C l/stripRate p l b C + linearError p l b C D₁

def earlyGain (p : Data) (l : ℕ) (b C D₁ c : ℝ) :=
  coupledGain c (2*p.b)*(2+stripError p l b C D₁)+linearError p l b C D₁

structure StripPrices (p : Data) (l : ℕ) (b C D₁ e : ℝ) : Prop where
  linear : 0 ≤ linearError p l b C D₁
  price : 0 ≤ stripError p l b C D₁
  positive : 0 < stripRate p l b C
  half : -pb p/2 ≤ stripRate p l b C
  lip : compositionLip p b C l ≤ stripRate p l b C
  damp : 0 < -pb p
  error : e ≤ delay p e
  small : 0 < e

theorem ForceJets.prices (h : ForceJets p l K b C M) (hs : Sections p)
    (he : e ∈ Ioc (0:ℝ) 1) (hD : 0 < D₁) : StripPrices p l b C D₁ e := by
  have hl := compositionLip_nonneg p b C l
  have hp := hs.damping
  have ha : 0 < stripRate p l b C :=
    add_pos_of_nonneg_of_pos hl (add_pos_of_pos_of_nonneg hp (abs_nonneg _))
  have hc : 0 ≤ linearError p l b C D₁ := by
    have hb := h.budget.1
    unfold linearError relaxAmount compositionBound
    positivity
  exact ⟨hc,add_nonneg (div_nonneg (Real.sqrt_nonneg _) ha.le) hc,ha,
    le_add_of_nonneg_of_le hl (le_add_of_nonneg_right (abs_nonneg _)),hs.strip_lip,
    neg_pos.mpr hs.2.2.2.2.1,delay_linear h.order (Ioc_subset_Icc_self he),he.1⟩

namespace StripPrices
variable (h : StripPrices p l b C D₁ e)
include h

theorem budget :
    stripRate p l b C * (stripError p l b C D₁ * delay p e) =
      compositionBound p b C l * delay p e +
        stripRate p l b C * (linearError p l b C D₁ * delay p e) := by
  rw [stripError,← mul_assoc,mul_add,mul_div_cancel₀ _ h.positive.ne',add_mul,mul_assoc]

theorem pay : compositionBound p b C l * e ≤ compositionBound p b C l * delay p e :=
  mul_le_mul_of_nonneg_left h.error (Real.sqrt_nonneg _)

theorem fast {a b₁ A₀ w : ℝ} (hb : 0 ≤ b₁)
    (ha : a ≤ A₀ + linearError p l b C D₁ * delay p e)
    (hw : w ≤ compositionBound p b C l*e + (-pb p/2*a + compositionLip p b C l*b₁)) :
    w ≤ -pb p/2*A₀ + stripRate p l b C * (b₁ + stripError p l b C D₁ * delay p e) := by
  rw [mul_add (stripRate _ _ _ _),h.budget]
  have hi := mul_le_mul_of_nonneg_right h.half (mul_nonneg h.linear (h.small.le.trans h.error))
  linarith only [hw,hi,mul_le_mul_of_nonneg_left ha (half_pos h.damp).le,
    mul_le_mul_of_nonneg_right h.lip hb,h.pay]

theorem slow {a b₁ w : ℝ} (hb : 0 ≤ b₁) (ha : a ≤ b₁ + linearError p l b C D₁ * delay p e)
    (hw : w ≤ compositionBound p b C l*e + compositionLip p b C l*a) :
    w ≤ stripRate p l b C * (b₁ + stripError p l b C D₁ * delay p e) := by
  rw [mul_add (stripRate _ _ _ _),h.budget]
  have hi := mul_le_mul_of_nonneg_right h.lip
    (add_nonneg hb (mul_nonneg h.linear (h.small.le.trans h.error)))
  linarith only [hw,hi,mul_le_mul_of_nonneg_left ha (compositionLip_nonneg p b C l),h.pay]

theorem positive_gain (hc : 0 < c) : 0 < earlyGain p l b C D₁ c := by
  have hi := h.price
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by unfold coupledGain; positivity) (by positivity)) h.linear

end StripPrices


end FoldManifolds
