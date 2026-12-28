module
public import Solution.RankMargin.Growth
public import Solution.WeakInput.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Costs of recovering physical labels are small on the eigenvalue scale
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {σ θ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

namespace Moderate

theorem absolute (h : Moderate p U) : Moderate p (fun e => |U e|) :=
  fun a ha => (h a ha).mono fun e he => by rwa [abs_abs]

theorem weight_power (hB : 1 ≤ p.B) :
    Moderate p (fun e => (q p (J p e))^p.h) := by
  obtain ⟨k,hk⟩ := exists_nat_gt p.h
  apply Subexp.mono ((weight hB).pow k)
  exact Eventually.of_forall fun e => by
    have hx : 1 ≤ q p (J p e) := le_add_of_nonneg_right (μ_nonneg p _)
    rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx hk.le

theorem tail_cost (hB : 1 ≤ p.B) (l : ℕ) (b C c : ℝ) :
    Moderate p (fun e => tailPrice p l b C e (Real.exp (c/e))) := by
  unfold tailPrice
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact (((const hB _).mul (exp hB _)).mul (const hB _)).mul
    ((const hB _).mul (reciprocal hB))

theorem input_cost (hB : 1 ≤ p.B) (l : ℕ) (b C c : ℝ) :
    Moderate p (fun e => inputPrice p l b C e (Real.exp (c/e))) := by
  have hx : Moderate p (fun e => discardBound p l b C e (Real.exp (c/e))) :=
    (((const hB _).mul (tail_cost hB _ _ _ _)).mul (const hB _)).plus (exp hB _) hB
  exact (const hB _).plus ((const hB _).mul
    (((exp hB _).mul (const hB _)).plus hx hB)) hB

theorem label_cost (hB : 1 ≤ p.B) (l : ℕ) (b C c : ℝ) :
    Moderate p (fun e => labelPrice p l b C e (Real.exp (c/e))) :=
  ((weight_power hB).mul ((input_cost hB _ _ _ _).pow _)).mul (const hB _)

end Moderate

end FoldManifolds
