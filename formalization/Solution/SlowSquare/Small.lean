module
public import Solution.SlowSquare.Cut
public import Solution.OrdersUp.Price
public import Solution.Threshold.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The chosen flat coefficient absorbs every moderate factor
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

def drive (p : Data) (b e : ℝ) := e*flatCoefficient p.B b e

theorem drive_pos (hB : 1 ≤ p.B) (hb : 0 < b) (he : 0 < e) :
    0 < drive p b e := by
  rw [drive,flatCoefficient_value (zero_lt_one.trans_le hB) he]
  positivity

theorem Moderate.drive_small (h : Moderate p α) (hB : 1 ≤ p.B)
    (hb : b ∈ Ioc 0 (Real.exp (-1))) (hK : 0 < K) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), drive p b e * |α e| ≤ K := by
  have hl := ((entry_frequency hB).small_turn (by norm_num : (0:ℝ) < 1/128)).eventually
    (eventually_lt_nhds hK)
  filter_upwards [h (1/2) (by norm_num),hl,Ioc_mem_nhdsGT zero_lt_one] with e he hk he'
  have hm : drive p b e ≤ Real.exp (-(J p e:ℝ)) :=
    (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right (drive_pos hB hb.1 he'.1).le he'.1)
      he'.2).trans (flatCoefficient_bounds p (zero_lt_one.trans_le hB) he'.1 hb).2
  apply le_trans (mul_le_mul hm he (abs_nonneg _) (Real.exp_pos _).le)
  apply le_trans _ hk.le
  rw [sizeCap,smallTurn,← Real.exp_add,Real.exp_le_exp,Nat.cast_pred (J_pos p e)]
  linarith

theorem slow_box_of_flat {m : ℕ} {V' D₀ : ℝ} (g : ForceJets p m K V' C D₀)
    (hR : p.R = flatReaction p.B b) (hB : 1 ≤ p.B) (hb : b ∈ Ioc 0 (Real.exp (-1))) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), SlowBox p e (drive p b e) := by
  have hl : Moderate p (stepLength p) := (entry_frequency hB).length g
  have ht := (hl.mul (Moderate.const hB (productScale p*(2*slowWidth p)))).drive_small
    hB hb (by norm_num : (0:ℝ) < 1/4)
  have hr := (hl.mul (Moderate.const hB (productScale p*slowWidth p*slowWidth p))).drive_small
    hB hb (show 0 < p.d/4 by linarith [g.scale])
  filter_upwards [ht,hr,Ioc_mem_nhdsGT g.entry,Ioc_mem_nhdsGT zero_lt_one] with e he hs he' he₁
  have hd := (drive_pos hB hb.1 he'.1).le
  refine ⟨g.order,g.length,g.cutoff,g.scale,he',he₁.2,hd,flat_feedback hR e,?_,?_⟩
  · rw [feedbackLip]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (le_abs_self _) hd).trans he)
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (le_abs_self _) hd).trans hs)

end FoldManifolds
