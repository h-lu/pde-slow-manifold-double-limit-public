module
public import Solution.Pairs.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative independence of the three low tests
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}


def lowTest (p : Data) (m : ℕ) (x y z : ℝ) :=
  inverseRow p m*x+y-entryLine p m*z

theorem two_rows (h : a ≠ b) (ha : |a*α+β| ≤ H) (hb : |b*α+β| ≤ H) :
    |β| ≤ (|a|+|b|)/|a-b| *H := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)),← abs_mul,
    show β*(a-b) = a*(b*α+β)-b*(a*α+β) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

theorem three_rows (h : a ≠ b) (hr : 0 < r) (hd : d ≠ 0)
    (h₀ : |r*α+β| ≤ H) (h₁ : |a*(α-d*γ)+β| ≤ H) (h₂ : |b*(α-d*γ)+β| ≤ H) :
    let B := (|a|+|b|)/|a-b|
    let A := (1+B)/r
    |α|+|β|+|γ| ≤ (A+B+(A+2/|a-b|)/|d|)*H := by
  intro B A
  have hb : |β| ≤ B*H := two_rows h h₁ h₂
  have ha : |α| ≤ A*H := by
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    have hx := abs_sub (r*α+β) β
    rw [add_sub_cancel_right,abs_mul,abs_of_pos hr] at hx
    linarith only [hx,hb,h₀]
  have hc : |α-d*γ| ≤ 2/|a-b| *H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)),← abs_mul,
      show (α-d*γ)*(a-b) = (a*(α-d*γ)+β)-(b*(α-d*γ)+β) by ring]
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
  have hg : |γ| ≤ (A+2/|a-b|)/|d| *H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr hd)]
    have hx := abs_sub α (α-d*γ)
    rw [sub_sub_cancel,abs_mul] at hx
    linarith only [hx,ha,hc]
  linarith only [ha,hb,hg]

theorem Sections.low_independent (hs : Sections p) (hL : 0 < p.L) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y z H : ℝ, (∀ m ≤ 2, |lowTest p m x y z| ≤ H) →
      |x|+|y|+|z| ≤ K*H := by
  have hm : inverseRow p 1 ≠ inverseRow p 2 := by
    intro e
    exact hs.slopes_ne hL (by rw [rootSlope_mul,rootSlope_mul,e])
  have hd := hs.2.2.2.2.2.1.ne
  have hr := hs.inverse_pos 0
  let B := (|inverseRow p 1|+|inverseRow p 2|)/|inverseRow p 1-inverseRow p 2|
  let A := (1+B)/inverseRow p 0
  have hb : 0 ≤ B := by unfold B; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A+B+(A+2/|inverseRow p 1-inverseRow p 2|)/|qb p|,by positivity,?_⟩
  intro x y z H h
  have hz (m : ℕ) (hm : 0 < m) (hm' : m ≤ 2) :
      |inverseRow p m*(x-qb p*z)+y| ≤ H := by
    have hi := h _ hm'
    rw [lowTest,entryLine,ite_eq_right hm.ne',rootSlope_mul] at hi
    exact (show inverseRow p m*(x-qb p*z)+y = inverseRow p m*x+y-qb p*inverseRow p m*z
      by ring) ▸ hi
  exact three_rows hm hr hd (by simpa [lowTest,entryLine] using h 0 (by decide))
    (hz 1 (by decide) (by decide)) (hz 2 (by decide) le_rfl)

end FoldManifolds

