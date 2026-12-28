module
public import Solution.PacketPair.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint pairs for each starting row in each of J+1 copies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}
variable {H₀ : ℕ} {I I' : Fin (H₀+1)} {J₀ J₁ : Fin H₀}

def carrier (n : ℕ) (I : Fin (H₀+1)) (J₀ : Fin H₀) :=
  (I.val*H₀ + J₀.val + 1) * (4*n)

def bandCap (H₀ : ℕ) := ((H₀+1)*H₀)*4 + 1

theorem carrier_start (n : ℕ) (I : Fin (H₀+1)) (J₀ : Fin H₀) :
    4*n ≤ carrier n I J₀ :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem carrier_limit (hn : H₀ ≤ n) (I : Fin (H₀+1)) (J₀ : Fin H₀) :
    carrier n I J₀ + J₀.val ≤ bandCap H₀ * n := by
  have hi : I.val ≤ H₀ := Nat.le_of_lt_succ I.isLt
  have hj : I.val*H₀+J₀.val+1 ≤ (H₀+1)*H₀ := by
    rw [Nat.add_mul,one_mul]
    have := Nat.mul_le_mul_right H₀ hi
    omega
  rw [bandCap,add_mul,one_mul,carrier,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hj) (J₀.isLt.le.trans hn)

theorem carrier_order (hn : H₀ ≤ n)
    (hc : I < I' ∨ I = I' ∧ J₀ < J₁) (hj : j < H₀) :
    carrier n I J₀ + J₀.val + j < carrier n I' J₁ := by
  have hi : I.val*H₀+J₀.val < I'.val*H₀+J₁.val := by
    rcases hc with hi|⟨rfl,hk⟩
    · have hh := Nat.mul_le_mul_right H₀ (show I.val+1 ≤ I'.val from hi)
      rw [Nat.add_mul,one_mul] at hh
      omega
    have : J₀.val < J₁.val := hk
    omega
  have hk := Nat.mul_le_mul_right (4*n)
    (show I.val*H₀+J₀.val+1+1 ≤ I'.val*H₀+J₁.val+1 by omega)
  rw [Nat.add_mul,one_mul] at hk
  unfold carrier
  omega

structure BandReady (p : Data) (n : ℕ) (e a : ℝ) : Prop where
  box : SlowBox p e a
  width : p.L = Real.pi
  positive : 0 < a
  rank : 2*J p e ≤ n
  horizon : 2 ≤ e*(n:ℝ)^2*last p e

end FoldManifolds

