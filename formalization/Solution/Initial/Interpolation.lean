module
public import Solution.Initial.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating the finite rows from the elliptically damped tail
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem defect_interpolation (p : Data) (hT : 0 < T) (x y : X) :
    T*‖x‖ ≤ T^2*‖resolvent p x‖+‖x+y‖+T*‖defect p x y‖ := by
  let a := T^2 • absX (resolvent p x)
  let b := absX (x+y)
  let c := T • absX (defect p x y)
  have hi : ‖T • x‖ ≤ ‖a+b+c‖ := by
    refine norm_le_of_coords (fun j => ?_)
    simp only [a,b,c,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,absX_apply,
      abs_mul,abs_of_pos hT,resolvent_row,abs_of_pos (inv_pos.mpr (q_pos p j))]
    apply le_trans _ (le_abs_self _)
    have hn := mul_nonneg hT.le (abs_nonneg (defect p x y j))
    rcases le_total (FoldManifolds.q p j) T with hh|hh
    · have hj : 1 ≤ T*(FoldManifolds.q p j)⁻¹ := by
        rwa [← div_eq_mul_inv,one_le_div (q_pos _ _)]
      have hk := mul_le_mul_of_nonneg_left hj (mul_nonneg hT.le (abs_nonneg (x j)))
      linarith only [hk,hn,abs_nonneg (x j+y j)]
    have hk : |x j| ≤ (FoldManifolds.q p j)⁻¹*|x j+y j|+|defect p x y j| := by
      have he := abs_sub ((resolvent p (x+y)) j) (defect p x y j)
      rw [show (resolvent p (x+y)) j-defect p x y j = x j by
        rw [defect,lp.coeFn_sub,Pi.sub_apply,sub_sub_cancel],resolvent_row,abs_mul,
        abs_of_pos (inv_pos.mpr (q_pos _ _)),lp.coeFn_add,Pi.add_apply] at he
      exact he
    have hj : T*(FoldManifolds.q p j)⁻¹ ≤ 1 := by
      rwa [← div_eq_mul_inv,div_le_one (q_pos _ _)]
    have hp := mul_nonneg (sq_nonneg T) (mul_nonneg (inv_pos.mpr (q_pos p j)).le
      (abs_nonneg (x j)))
    linarith only [mul_le_mul_of_nonneg_left hk hT.le,mul_le_mul_of_nonneg_right hj
      (abs_nonneg (x j+y j)),hp]
  have hu := hi.trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  simpa only [a,b,c,norm_smul,norm_absX,Real.norm_of_nonneg hT.le,
    Real.norm_of_nonneg (sq_nonneg _)] using hu

theorem defect_controls (hT : 0 < T)
    (h₁ : ‖resolvent p x‖ ≤ δ) (h₂ : ‖defect p x y‖ ≤ 2*δ)
    (h₃ : ‖y‖ ≤ L*(‖x‖+A)) (h₄ : L+1 ≤ T/2) :
    T/2*‖x‖ ≤ (T^2+2*T)*δ+L*A := by
  linarith only [defect_interpolation p hT x y,mul_le_mul_of_nonneg_left h₁ (sq_nonneg T),
    mul_le_mul_of_nonneg_left h₂ hT.le,h₃,norm_add_le x y,mul_le_mul_of_nonneg_right h₄
      (norm_nonneg x)]

theorem defect_force (h₁ : ‖resolvent p x‖ ≤ δ) (h₂ : ‖defect p x y‖ ≤ 2*δ) :
    ‖resolvent p y‖ ≤ ‖x‖+3*δ := by
  have he : resolvent p y = defect p x y+x-resolvent p x := by rw [defect,map_add]; abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) h₁).trans (by linarith only [h₂]))

end FoldManifolds

