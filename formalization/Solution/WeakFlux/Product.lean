module
public import Solution.HeatRows.Low
public import Solution.Elliptic.Linearize
public import Solution.Dynamics.CutBounds
public import Solution.Cone.Loads
public import Solution.Shadow.Weights
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear form of the flat feedback on the slow fluctuation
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
variable {a₀ b₀ c₀ U₀ V₀ H₀ C₀ : ℝ} {X₀ X₁ Z W₀ W₁ Y Y₀ : ℝ → X}

def slowProduct (p : Data) (n : ℕ) (a : ℝ) (v w : X) : X :=
  a • P n (Q (mulX p v w))

theorem slowProduct_comm (v w : X) : slowProduct p n a v w = slowProduct p n a w v := by
  rw [slowProduct,slowProduct,mulX_comm]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem slowProduct_add (v w z : X) :
    slowProduct p n a (v+w) z = slowProduct p n a v z + slowProduct p n a w z := by
  simp only [slowProduct,mulX_add_left hh hL,Q_add,P_add,smul_add]

theorem slowProduct_sub (v w z : X) :
    slowProduct p n a (v-w) z = slowProduct p n a v z - slowProduct p n a w z := by
  simp only [slowProduct,mulX_sub_left hh hL,Q_sub,P_sub,smul_sub]

theorem slowProduct_sub_right (v w z : X) :
    slowProduct p n a v (w-z) = slowProduct p n a v w - slowProduct p n a v z := by
  rw [slowProduct_comm,slowProduct_sub hh hL,slowProduct_comm w,slowProduct_comm z]

theorem slowProduct_scale (a b : ℝ) (v w : X) :
    slowProduct p n a v (b • w) = b • slowProduct p n a v w := by
  rw [slowProduct,slowProduct,mulX_smul_right hh hL,Q_smul,P_smul,smul_comm]

theorem slowProduct_diff (v w : X) :
    slowProduct p n a v v - slowProduct p n a w w = slowProduct p n a (v+w) (v-w) := by
  rw [slowProduct_add hh hL,slowProduct_sub_right hh hL,slowProduct_sub_right hh hL,
    slowProduct_comm w v]
  abel

theorem slowProduct_lower (ha : 0 ≤ a) (hi : i ∈ Icc (-p.h) p.h) (v w : X) :
    ‖lower p i (slowProduct p n a v w)‖ ≤ a*productScale p*‖v‖*‖lower p i w‖ := by
  rw [slowProduct,lower_smul hi.2,lower_P p hi.2,lower_Q hi.2,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ha,mul_assoc (a*productScale p),mul_assoc a,← mul_assoc (productScale p)]
  exact mul_le_mul_of_nonneg_left ((norm_P_le _ _).trans ((norm_Q_le _).trans
    (mulX_lower hh hL hi v w))) ha

theorem slowProduct_norm (ha : 0 ≤ a) (v w : X) :
    ‖slowProduct p n a v w‖ ≤ a*productScale p*‖v‖*‖w‖ := by
  simpa using slowProduct_lower (n := n) hh hL ha (i := p.h) ⟨by linarith,le_rfl⟩ v w

theorem slowProduct_cont (n : ℕ) (a : ℝ)
    (hx : ContinuousOn x (Icc l u)) (hy : ContinuousOn y (Icc l u)) :
    ContinuousOn (fun t => slowProduct p n a (x t) (y t)) (Icc l u) :=
  ((projectionCL n).continuous.comp_continuousOn (removeCL.continuous.comp_continuousOn
    (((productCL hh hL).continuous.comp_continuousOn hx).clm_apply hy))).const_smul a

end FoldManifolds
