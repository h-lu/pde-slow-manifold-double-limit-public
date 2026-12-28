module
public import Solution.Threshold.Flat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Starting rates and the loss in the flat coefficient
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {a : ℝ} {e : ℕ → ℝ} {N : ℕ → ℕ}

theorem M_pi (hπ : p.L = Real.pi) (t : ℝ) :
    M p t = ((J p t:ℝ) - 1)^2 := by
  rw [M,μ_pi p hπ,Nat.cast_pred (J_pos p t)]

theorem J_real_limit (hB : 0 < p.B) :
    Tendsto (fun t => (J p t:ℝ)) (𝓝[>] 0) atTop :=
  tendsto_natCast_atTop_atTop.comp (J_tendsto p hB)

theorem M_tendsto (hπ : p.L = Real.pi) (hB : 0 < p.B) :
    Tendsto (M p) (𝓝[>] 0) atTop := by
  simp_rw [show M p = fun t => ((J p t:ℝ)-1)^2 from funext (M_pi hπ), sub_eq_add_neg]
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_atTop_add_const_right _ _ (J_real_limit hB))

theorem J_div_M (hπ : p.L = Real.pi) (hB : 0 < p.B) :
    Tendsto (fun t => (J p t:ℝ) / M p t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => (J p t:ℝ) - 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ (J_real_limit hB)
  have hh := (tendsto_inv_atTop_zero.comp ht).add ((M_tendsto hπ hB).const_div_atTop 1)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t hp
  dsimp only [Function.comp_apply]
  rw [M_pi hπ]
  field_simp
  ring

theorem logJ_div_M (hπ : p.L = Real.pi) (hB : 0 < p.B) :
    Tendsto (fun t => Real.log (J p t) / M p t) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun t =>
    div_nonneg (Real.log_natCast_nonneg _) (μ_nonneg p _))) ?_ (J_div_M hπ hB)
  exact Eventually.of_forall fun t =>
    div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos
      (show (0:ℝ) < J p t by exact_mod_cast J_pos p t)).trans (sub_le_self _ zero_le_one))
      (μ_nonneg _ _)

theorem flat_loss (hπ : p.L = Real.pi) (hB : 0 < p.B) (ha : 0 < a) :
    Tendsto (fun t => Real.log (flatCoefficient p.B a t) / M p t) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : Tendsto (fun t => Real.exp (p.B/t) / M p t) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le (μ_nonneg _ _))
      (Eventually.of_forall fun t => div_le_div_of_nonneg_right (J_lower p t) (μ_nonneg _ _))
      (J_div_M hπ hB)
  have h := ((M_tendsto hπ hB).const_div_atTop (Real.log a)).sub h₀
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [flatCoefficient_value hB ht, Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp,
    ← sub_div, sub_eq_add_neg]

theorem Joint.above_start (h : Joint e N) (hπ : p.L = Real.pi) (hB : 0 < p.B)
    (ha : Above (ratio p e N) 0) : ∀ᶠ j in atTop, J p (e j) < N j := by
  obtain ⟨δ,hδ,hx⟩ := ha
  have ht := ((logJ_div_M hπ hB).comp h.2.1).eventually (eventually_lt_nhds hδ)
  filter_upwards [hx,ht] with j hj hj'
  rw [zero_add] at hj
  by_contra! hn
  have hl := Real.log_le_log (show 0 < (N j:ℝ) by exact_mod_cast (h.1 j).2)
    (Nat.cast_le.mpr hn)
  exact not_lt.mpr (hj.trans (div_le_div_of_nonneg_right hl (μ_nonneg p _))) hj'

theorem Joint.J_limit (h : Joint e N) (hB : 0 < p.B) :
    Tendsto (fun j => J p (e j)) atTop atTop := (J_tendsto p hB).comp h.2.1

end FoldManifolds
