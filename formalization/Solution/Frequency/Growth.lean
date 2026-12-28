module
public import Solution.Plane.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth estimates common to the two asymptotic regimes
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

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

def sizeCap (σ : ℝ) (j : ℕ) := Real.exp (σ*j)
def smallTurn (σ : ℝ) (j : ℕ) := Real.exp (-(64*σ*j))

structure HighSequence (f : Filter ι) (e : ι → ℝ) (ν : ι → ℕ) : Prop where
  large : Tendsto ν f atTop
  rate : ∀ᶠ x in f, e x ∈ Ioc 0 1
  scale : Tendsto (fun x => (e x)⁻¹^4*spacing (ν x)) f (𝓝 0)

def Subexp (f : Filter ι) (ν : ι → ℕ) (X : ι → ℝ) : Prop :=
  ∀ σ > 0, ∀ᶠ x in f, |X x| ≤ sizeCap σ (ν x)

theorem sizeCap_pos (σ : ℝ) (j : ℕ) : 0 < sizeCap σ j := Real.exp_pos _
theorem smallTurn_pos (σ : ℝ) (j : ℕ) : 0 < smallTurn σ j := Real.exp_pos _

theorem sizeCap_limit (h : Tendsto ν f₁ atTop) (hs : 0 < σ) :
    Tendsto (fun x => sizeCap σ (ν x)) f₁ atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp h).const_mul_atTop hs)

theorem size_product (σ : ℝ) (j : ℕ) :
    sizeCap (σ/2) j*sizeCap (σ/2) j = sizeCap σ j := by
  unfold sizeCap
  rw [← Real.exp_add]; congr 1; ring

namespace Subexp

theorem bound (h : Subexp f₁ ν X₁) (hs : 0 < σ) :
    ∀ᶠ x in f₁, X₁ x ≤ sizeCap σ (ν x) :=
  (h σ hs).mono fun _ hx => (le_abs_self _).trans hx

theorem mono (h : Subexp f₁ ν X₁) (h₁ : ∀ᶠ x in f₁, |X₂ x| ≤ X₁ x) :
    Subexp f₁ ν X₂ := fun _ hs => (h₁.and (h.bound hs)).mono fun _ hx => hx.1.trans hx.2

theorem mul (h : Subexp f₁ ν X₁) (h' : Subexp f₁ ν X₂) :
    Subexp f₁ ν (fun x => X₁ x*X₂ x) := by
  intro σ hs
  filter_upwards [h _ (half_pos hs),h' _ (half_pos hs)] with x hx hy
  rw [abs_mul,← size_product]
  exact mul_le_mul hx hy (abs_nonneg _) (sizeCap_pos _ _).le

theorem add (h : Subexp f₁ ν X₁) (h' : Subexp f₁ ν X₂) (hv : Tendsto ν f₁ atTop) :
    Subexp f₁ ν (fun x => X₁ x+X₂ x) := by
  intro σ hs
  filter_upwards [h _ (half_pos hs),h' _ (half_pos hs),
    (sizeCap_limit hv (half_pos hs)).eventually (eventually_ge_atTop 2)] with x hx hy hz
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← two_mul,← size_product σ]
  exact mul_le_mul_of_nonneg_right hz (sizeCap_pos _ _).le

theorem const (h : Tendsto ν f₁ atTop) (c : ℝ) : Subexp f₁ ν (fun _ => c) :=
  fun _ hs => (sizeCap_limit h hs).eventually (eventually_ge_atTop _)

theorem pow (h : Subexp f₁ ν X₁) (n : ℕ) : Subexp f₁ ν (fun x => X₁ x^n) := by
  induction n with
  | zero =>
    intro σ hs
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [pow_zero,abs_one]; exact Real.one_le_exp_iff.mpr (by positivity)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem freq (h : Tendsto ν f₁ atTop) : Subexp f₁ ν (fun x => (ν x:ℝ)) := by
  intro σ hs
  have ht : Tendsto (fun x => σ*(ν x:ℝ)) f₁ atTop :=
    (tendsto_natCast_atTop_atTop.comp h).const_mul_atTop hs
  filter_upwards [((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).eventually
    (eventually_le_nhds hs)] with x hx
  simp only [Function.comp_apply,pow_one,Real.exp_neg,← div_eq_mul_inv] at hx
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_iff_right₀ hs).mp ((div_le_iff₀ (Real.exp_pos _)).mp hx)

end Subexp

end FoldManifolds
