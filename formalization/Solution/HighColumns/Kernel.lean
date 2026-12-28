module
public import Solution.HighColumns.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An interior modulus for the heat semigroup uniform in the frequency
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

theorem exp_interior (ha : 0 < a) (hc : 0 ≤ c) (ht : a ≤ t)
    (hs : t ≤ s) (hd : s-t ≤ a^2) :
    |Real.exp (-c*s) - Real.exp (-c*t)| ≤ a := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hc))))]
  rw [neg_mul,neg_mul,Real.exp_neg,Real.exp_neg]
  have hp := Real.exp_pos (c*t)
  have hq := Real.exp_pos (c*s)
  have hi := Real.add_one_le_exp (c*t-c*s)
  rw [Real.exp_sub,le_div_iff₀ hq] at hi
  have hu : c*(s-t) ≤ a*Real.exp (c*t) := by
    have he : c*a ≤ Real.exp (c*t) := (mul_le_mul_of_nonneg_left ht hc).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    linarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left he ha.le]
  rw [← one_div,← one_div,div_sub_div _ _ hp.ne' hq.ne', div_le_iff₀ (by positivity)]
  linarith only [hi,mul_le_mul_of_nonneg_right hu hq.le]

theorem heatPair_interior (p : Data) (he : 0 ≤ e) (ha : 0 < a) (ht : a ≤ t)
    (hs : t ≤ s) (hd : s-t ≤ a^2) (v : E) :
    ‖heatPair p e s v - heatPair p e t v‖ ≤ 2*a*‖v‖ := by
  have ht' := ha.le.trans ht
  have hs' := ht'.trans hs
  refine (pair_norm_le _).trans ?_
  rw [WithLp.sub_fst,WithLp.sub_snd,two_mul,add_mul]
  apply add_le_add
  · refine le_trans (norm_le_of_coords_mul ha.le ?_)
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ v) ha.le)
    intro j
    rw [lp.coeFn_sub,Pi.sub_apply,heatPair_fst _ _ hs',heatPair_fst _ _ ht',
      ← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (exp_interior ha (μ_nonneg _ _) ht hs hd) (abs_nonneg _)
  · refine le_trans (norm_le_of_coords_mul ha.le ?_)
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ v) ha.le)
    intro j
    rw [lp.coeFn_sub,Pi.sub_apply,heatPair_snd _ he hs',heatPair_snd _ he ht',
      ← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (exp_interior ha (mul_nonneg he (μ_nonneg _ _)) ht hs hd) (abs_nonneg _)

end FoldManifolds

