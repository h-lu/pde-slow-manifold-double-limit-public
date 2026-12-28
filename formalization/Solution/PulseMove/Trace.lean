module
public import Solution.PulseMove.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative control on the entire backward interval and on both sides of a hit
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
namespace ColumnMotion
variable (h : ColumnMotion p e L Y F)
include h

theorem weight (ht : t ∈ stepInterval p e) (hs : s ∈ stepInterval p e) :
    Real.exp (-(rootRate p e L)*|s-t|)*‖Y s‖ ≤ ‖Y t‖ := by
  refine le_trans ?_ (h.control _ ht _ hs)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases le_total t s with h₀|h₀
  · rw [pastWeight_future p h.rate.le _ h₀,mul_one,pulse,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (le_add_of_nonneg_left (slowRate_nonneg p h.rate.le _))) (abs_nonneg _)
  rw [pastWeight_past p h.rate.le _ h₀,pulse,tilt,← Real.exp_add,rootRate,
    abs_of_nonpos (sub_nonpos.mpr h₀),Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem backward (ht : t ∈ stepInterval p e) (hs : s ∈ Icc (past p e) t) :
    Real.exp (rootRate p e L*(s-t))*‖Y s‖ ≤ ‖Y t‖ := by
  have hi := h.weight ht (Icc_subset_Icc_right ht.2 hs)
  rwa [abs_of_nonpos (sub_nonpos.mpr hs.2),neg_mul_neg] at hi

theorem from_hit (ht : t ∈ stepInterval p e) (hs : s ∈ stepInterval p e) :
    ‖Y s‖ ≤ Real.exp (rootRate p e L*|s-t|)*‖Y t‖ := by
  have hi := h.weight ht hs
  rwa [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hi

theorem tail (ht : t ∈ stepInterval p e)
    (hh : 1+4*L ≤ slowRate p e (J p e)-rootRate p e L) :
    ‖(Y t).snd - P (J p e) (Y t).snd‖ ≤ ‖Y t‖/4 := by
  have hd : 0 < 1+4*L := by linarith [h.lip]
  have hi := h.dyn.slow_heat.restrict le_rfl ht.1 ht.2
  have hg (j) (hj : J p e ≤ j) : 1+4*L ≤ e*μ p j-rootRate p e L :=
    hh.trans (sub_le_sub_right (slowRate_mono p h.rate.le hj) _)
  refine (hi.bound_above hd hg h.start (D₁ := L*‖Y t‖) ?_).trans ?_
  · intro r hr
    refine (mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ _).trans
      (h.size _ (Icc_subset_Icc_right ht.2 hr))) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.backward ht hr) h.lip
  · rw [div_le_div_iff₀ hd (by norm_num)]
    linarith only [norm_nonneg (Y t)]

end ColumnMotion

end FoldManifolds

