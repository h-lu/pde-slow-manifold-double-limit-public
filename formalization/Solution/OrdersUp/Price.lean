module
public import Solution.OrdersUp.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth slower than every exponential in the last starting frequency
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

def Moderate (p : Data) (U : ℝ → ℝ) :=
  Subexp (𝓝[>] (0:ℝ)) (fun e => J p e-1) U

namespace Moderate
theorem const (hB : 1 ≤ p.B) (a : ℝ) : Moderate p (fun _ => a) := (entry_frequency hB).scalar a

theorem plus (h : Moderate p U) (h' : Moderate p V) (hB : 1 ≤ p.B) :
    Moderate p (fun e => U e + V e) :=
  Subexp.add h h' (entry_frequency hB).large

theorem mul (h : Moderate p U) (h' : Moderate p V) :
    Moderate p (fun e => U e*V e) := Subexp.mul h h'

theorem pow (h : Moderate p U) (d : ℕ) :
    Moderate p (fun e => U e ^ d) := Subexp.pow h d

theorem by_eq (h : Moderate p U) (he : ∀ e, U e = V e) : Moderate p V := Subexp.congr h he

theorem reciprocal (hB : 1 ≤ p.B) : Moderate p (fun e => e⁻¹) :=
  (entry_frequency hB).reciprocal

theorem exp (hB : 1 ≤ p.B) (a : ℝ) : Moderate p (fun e => Real.exp (a/e)) :=
  (entry_frequency hB).exponential a

theorem weight (hB : 1 ≤ p.B) : Moderate p (fun e => q p (J p e)) :=
  ((const hB 1).plus ((entry_frequency hB).successor p) hB).by_eq
    fun e => by rw [Nat.sub_add_cancel (J_pos p e)]; rfl

theorem comp_cost (h : Moderate p U) (hB : 1 ≤ p.B) (l : ℕ) (C a : ℝ) :
    Moderate p (fun e => compCost p C (U e) l a) := by
  induction l generalizing a with
  | zero => exact const hB 0
  | succ l ih =>
    simp only [compCost]
    by_cases ha : a ≤ 1
    · simp only [ite_eq_left ha]
      exact (const hB _).mul ((const hB _).plus h hB)
    simp only [ite_eq_right ha]
    exact (ih _).plus (((const hB _).mul (ih _)).mul h) hB

end Moderate

end FoldManifolds

