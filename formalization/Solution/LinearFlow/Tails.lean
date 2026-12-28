module
public import Solution.LinearFlow.Integral
public import Solution.Mixed.Integral
public import Solution.Elliptic.Ranks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncating a projected source gains two orders over the whole time interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s K B R : ℝ} {Y Z F G : Path} {x y : E}

def restrictPair (n : ℕ) : E →L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap ∘L
    ((projectionCL n ∘L fastCL).prod (projectionCL n ∘L slowCL))

theorem restrictPair_apply (n : ℕ) (x : E) :
    restrictPair n x = pt (P n x.fst) (P n x.snd) := rfl

theorem restrictPair_norm (n : ℕ) (x : E) : ‖restrictPair n x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_P_le _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_P_le _ _) _)

theorem restrictPair_obs (hs : s ≤ p.h) (n : ℕ) (x : E) :
    restrictPair n (obs p s x) = obs p s (restrictPair n x) :=
  pt_ext (lower_P _ hs _ _).symm (lower_P _ hs _ _).symm

theorem omitted_pair (hs : s ≤ p.h) (n : ℕ) (x : E) :
    ‖obs p s (x - restrictPair n x)‖ ≤ (q p n)^((s-p.h)/2) * ‖x‖ := by
  have hq := Real.rpow_pos_of_pos (q_pos p n) ((s-p.h)/2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,
    ← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (lower_tail_estimate p hs x.fst n) _)
    (pow_le_pow_left₀ (norm_nonneg _) (lower_tail_estimate p hs x.snd n) _)

theorem HighPair.heat_decay (he : e ∈ Ioc 0 1) (hx : HighPair n x) (ht : 0 ≤ t) :
    ‖heatPair p e t x‖ ≤ Real.exp (-(e*μ p n)*t)*‖x‖ := by
  have hd {v : X} (hv : TailOnly n v) (j : ℕ) {a : ℝ} (ha : e*μ p j ≤ a) :
      |Real.exp (-a*t)*v j| ≤ Real.exp (-(e*μ p n)*t)*|v j| := by
    rcases lt_or_ge j n with hj|hj
    · simp [hv j hj]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((mul_le_mul_of_nonneg_left (μ_mono p hj) he.1.le).trans ha)) ht)) (abs_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,
    ← mul_pow,← mul_pow]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_coords_mul (Real.exp_pos _).le ?_) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_coords_mul (Real.exp_pos _).le ?_) _)
  · intro j
    rw [heatPair_fst p e ht]
    exact hd hx.1 j (mul_le_of_le_one_left (μ_nonneg p j) he.2)
  · intro j
    rw [heatPair_snd p he.1.le ht]
    exact hd hx.2 j le_rfl

theorem high_omitted (hs : s ≤ p.h) (n : ℕ) (x : E) :
    HighPair n (obs p s (x - restrictPair n x)) := by
  constructor <;> intro j hj <;>
    simp only [obs,pt_fst,pt_snd,fast_sub,slow_sub,lower_coord p hs,lp.coeFn_sub,Pi.sub_apply,
      restrictPair_apply,P_apply,ite_eq_left (show keeps n j from Or.inr hj),sub_self,mul_zero]

theorem omitted_integral (hL : 0 < p.L) (he : e ∈ Ioc 0 1) (hs : s ∈ Icc (-p.h) p.h)
    (hn : 0 < n) (ht : t ∈ Icc l u) (hb : 0 ≤ B) (hf : ∀ r ∈ Icc l u, ‖F r‖ ≤ B) :
    ‖∫ r in l..t, heatPair p e (t-r) (obs p s (F r - restrictPair n (F r)))‖ ≤
      inverseScale p / e * (n:ℝ)^(s-p.h-2) * B := by
  have hq := Real.rpow_pos_of_pos (q_pos p n) ((s-p.h)/2)
  have hd := mul_pos he.1 (μ_pos p hL hn)
  refine (norm_integral_decaying hd (mul_nonneg hq.le hb) (fun r hr => ?_)).trans ?_
  · rw [uIcc_of_le ht.1] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
    exact (HighPair.heat_decay he (high_omitted hs.2 _ _) (sub_nonneg.mpr hr.2)).trans
      (mul_le_mul_of_nonneg_left ((omitted_pair hs.2 _ _).trans
        (mul_le_mul_of_nonneg_left (hf r (Icc_subset_Icc_right ht.2 hr)) hq.le)) (Real.exp_pos _).le)
  · refine le_trans (le_of_eq (show _ = ((q p n)^((s-p.h)/2) / μ p n) * (B/e)
      from by ring)) ?_
    exact (mul_le_mul_of_nonneg_right (two_orders_scale hL hs hn)
      (div_nonneg hb he.1.le)).trans_eq (by ring)

end FoldManifolds
