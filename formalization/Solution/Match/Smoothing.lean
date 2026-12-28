module
public import Solution.Initial.Family
public import Solution.Tangent.Iterations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong convergence from weak observations and a common positive age
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem RowSmooth.difference (hx : RowSmooth p A x) (hy : RowSmooth p A y) :
    RowSmooth p (2*A) (x-y) := by
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,two_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (q_pos _ _).le).trans ?_
  rw [mul_add]
  exact add_le_add (hx j) (hy j)

theorem RowSmooth.interpolate (hx : RowSmooth p A x) (hL : 0 < p.L) (hR : 0 < R) :
    ‖x‖ ≤ R*‖lower p (p.h-1) x‖+|A/R| *‖firstWeights p‖ := by
  let f := lower p (p.h-1) x
  let z := firstWeights p
  have hi : ‖x‖ ≤ ‖R • absX f + (A/R) • z‖ := by
    apply norm_le_of_coords
    intro j
    have ht := (firstWeights_pos hL j)
    have ha := (mul_nonneg (q_pos p j).le (abs_nonneg _)).trans (hx j)
    rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,absX_apply,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    apply le_trans _ (le_abs_self _)
    have hv : |f j| = z j*|x j| := by
      unfold f
      rw [lower_coord p (by linarith : p.h-1 ≤ p.h),
        show (p.h-1-p.h)/2 = -(1:ℝ)/2 by ring,abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
      exact congrArg (· * |x j|) (firstWeights_apply hL _).symm
    have hw : 0 < z j := ht
    rcases le_total 1 (R*z j) with hh|hh
    · rw [hv,← mul_assoc]
      exact (le_mul_of_one_le_left (abs_nonneg _) hh).trans
        (le_add_of_nonneg_right (by positivity))
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hz : z j*z j*FoldManifolds.q p j = 1 := by
      unfold z
      rw [firstWeights_apply hL,← Real.rpow_add (q_pos _ _),
        show -(1:ℝ)/2+ -1/2 = -1 by ring,Real.rpow_neg_one,inv_mul_cancel₀ (q_pos p j).ne']
    rw [div_mul_eq_mul_div,le_div_iff₀ hR]
    have hu := mul_le_mul_of_nonneg_left hh (abs_nonneg (x j))
    have hk := mul_le_mul_of_nonneg_left (hx j) (sq_nonneg (z j))
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [hu,hk,congrArg (· * |x j|) hz]
  refine hi.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul,Real.norm_of_nonneg hR.le,norm_absX,norm_smul,Real.norm_eq_abs]

theorem RowSmooth.uniform (hL : 0 < p.L) (A : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ x y : X, RowSmooth p A x → RowSmooth p A y →
    ‖lower p (p.h-1) (x-y)‖ ≤ η → ‖x-y‖ < δ := by
  obtain ⟨R,hR,hR'⟩ := exists_gt (max 0 (|2*A| *‖firstWeights p‖/(δ/2))) |>.imp
    (fun r hr => max_lt_iff.mp hr)
  have hi : |2*A/R| *‖firstWeights p‖ < δ/2 := by
    rw [abs_div,abs_of_pos hR,div_mul_eq_mul_div,div_lt_iff₀ hR]
    linarith only [(div_lt_iff₀ (half_pos hδ)).mp hR']
  refine ⟨δ/2/R,by positivity,fun x y hx hy hh => ?_⟩
  have ht := (le_div_iff₀ hR).mp hh
  exact ((hx.difference hy).interpolate hL hR).trans_lt (by linarith)

end FoldManifolds
