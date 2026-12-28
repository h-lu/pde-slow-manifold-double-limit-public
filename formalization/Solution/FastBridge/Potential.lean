module
public import Solution.FastBridge.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected multiplication with a separate constant part
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}

def fastProduct (p : Data) (n : ℕ) (v w : X) := P n (mulX p v w)
def multSize (p : Data) (v : X) := |v 0| + productScale p * ‖Q v‖

theorem multSize_nn (p : Data) (v : X) : 0 ≤ multSize p v :=
  add_nonneg (abs_nonneg _) (mul_nonneg (productScale_nonneg _) (norm_nonneg _))

theorem multSize_bound (h₀ : |v 0| ≤ a) (hq : ‖Q v‖ ≤ b) :
    multSize p v ≤ a + productScale p*b :=
  add_le_add h₀ (mul_le_mul_of_nonneg_left hq (productScale_nonneg _))

theorem fastProduct_comm (v w : X) : fastProduct p n v w = fastProduct p n w v := by
  rw [fastProduct,fastProduct,mulX_comm]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem fastProduct_add (x y z : X) :
    fastProduct p n (x+y) z = fastProduct p n x z + fastProduct p n y z := by
  simp only [fastProduct,mulX_add_left hh hL,P_add]

theorem fastProduct_sub (x y z : X) :
    fastProduct p n (x-y) z = fastProduct p n x z - fastProduct p n y z := by
  simp only [fastProduct,mulX_sub_left hh hL,P_sub]

theorem fastProduct_sub_right (x y z : X) :
    fastProduct p n x (y-z) = fastProduct p n x y - fastProduct p n x z := by
  rw [fastProduct_comm,fastProduct_sub hh hL,fastProduct_comm y,fastProduct_comm z]

theorem fastProduct_smul (a : ℝ) (v w : X) :
    fastProduct p n (a • v) w = a • fastProduct p n v w := by
  rw [fastProduct,fastProduct,mulX_smul_left hh hL,P_smul]

theorem fastProduct_scale (a : ℝ) (v w : X) :
    fastProduct p n v (a • w) = a • fastProduct p n v w := by
  rw [fastProduct,fastProduct,mulX_smul_right hh hL,P_smul]

theorem fastProduct_flat (a : ℝ) (w : X) :
    fastProduct p n (flat a) w = a • P n w := by
  rw [fastProduct,mulX_flat hh hL,P_smul]

theorem fastProduct_lower (hi : i ∈ Icc (-p.h) p.h) (v w : X) :
    ‖lower p i (fastProduct p n v w)‖ ≤ productScale p*‖v‖*‖lower p i w‖ := by
  rw [fastProduct,lower_P p hi.2]
  exact (norm_P_le _ _).trans (mulX_lower hh hL hi _ _)

theorem fastProduct_separate (hi : i ∈ Icc (-p.h) p.h) (v w : X) :
    ‖lower p i (fastProduct p n v w)‖ ≤ multSize p v * ‖lower p i w‖ := by
  have hv : v = flat (v 0) + Q v := by rw [Q,P_one,add_sub_cancel]
  conv_lhs => arg 1; arg 3; arg 3; rw [hv]
  rw [fastProduct_add hh hL,fastProduct_flat hh hL,lower_add p hi.2,
    lower_smul hi.2,lower_P p hi.2,multSize,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_P_le _ _) (abs_nonneg _))
      (fastProduct_lower hh hL hi _ _))

theorem fastProduct_size (v w : X) :
    ‖fastProduct p n v w‖ ≤ multSize p v * ‖w‖ := by
  simpa using fastProduct_separate (n := n) hh hL (i := p.h) ⟨by linarith,le_rfl⟩ v w

end FoldManifolds

