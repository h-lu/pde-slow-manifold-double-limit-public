module
public import Solution.Recovery.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided distance estimates with a common constant for all ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {a d P₀ : ℝ}

def liftCost (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :=
  E₀*(2+(J p e:ℝ)^2) +
    tailJetCost p l b C M H N E₀ * (allTimeCost p l b C e+1) * logLoss p (J p e) + e + 2

theorem meanPath_lip (p : Data) (he : 0 ≤ e) (x y : D) :
    ‖meanPath p e x.fst - meanPath p e y.fst‖ ≤ e * ‖x-y‖ := by
  rw [clock_difference,ptSlow_apply,pt_slow_norm,norm_flat,abs_mul,abs_neg,abs_of_nonneg he,
    ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ (x-y)) he

theorem active_correction_lip (p : Data) (n : ℕ) (e : ℝ) (x y : D) :
    ‖slowAxis (x.snd-activeLow p n e x.snd) -
      slowAxis (y.snd-activeLow p n e y.snd)‖ ≤ 2 * ‖x-y‖ := by
  rw [← map_sub,slowAxis_norm,sub_sub_sub_comm,← map_sub,two_mul]
  have hs : ‖x.snd-y.snd‖ ≤ ‖x-y‖ := WithLp.norm_snd_le _ (x-y)
  exact (norm_sub_le _ _).trans (add_le_add hs ((activeLow_norm _ _ _ _).trans hs))

namespace JetPlan
variable (q : JetPlan p l n K b C M e H N E₀ S)
include q

theorem lift_cost_pos (hx : x ∈ jetDomain p e) : 0 < liftCost p l b C M e H N E₀ := by
  have h1 := zero_le_one.trans (q.all_time hx).one
  have h2 := logLoss_pos p (J_pos p e)
  have h3 := q.price_nn
  have h4 := q.cost
  have he := q.chain.parameter.1
  unfold liftCost
  positivity

theorem lift_lip (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e) :
    ‖lift n (S.m e n).ψ x - lift n (S.m e n).ψ y‖ ≤ liftCost p l b C M e H N E₀ * ‖x-y‖ := by
  rw [q.wide.lift_start hx.1,q.wide.lift_start hy.1, add_sub_add_comm,
    add_sub_add_comm,add_sub_add_comm,liftCost,add_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (active_correction_lip p n e x y))
  refine (norm_add_le _ _).trans (add_le_add ?_ (meanPath_lip p q.chain.parameter.1.le x y))
  exact (norm_add_le _ _).trans (add_le_add (q.base.lip q.cost q.force.order hx hy)
    (q.tail_lip le_rfl hx hy))

end JetPlan

def liftInverseCost (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :=
  e⁻¹ + labelCost p l b C e E₀ * (1 + liftCost p l b C M e H N E₀ * e⁻¹)

def chartCost (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :=
  max 1 (max (liftCost p l b C M e H N E₀) (liftInverseCost p l b C M e H N E₀))

theorem chartCost_pos (p : Data) (l : ℕ) (b C M e H N E₀ : ℝ) :
    0 < chartCost p l b C M e H N E₀ := zero_lt_one.trans_le (le_max_left _ _)

theorem par_time_norm (t : ℝ) : ‖par t 0‖ = |t| := by
  simp [WithLp.prod_norm_eq_of_L2,Real.sqrt_sq_eq_abs]

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
include q

theorem lower_lip (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e) :
    ‖x-y‖ ≤ liftInverseCost p l b C M e H N E₀ *
      ‖lift n (S.m e n).ψ x - lift n (S.m e n).ψ y‖ := by
  let z := par x.fst y.snd
  let g := lift n (S.m e n).ψ
  let U := liftCost p l b C M e H N E₀
  let L := labelCost p l b C e E₀
  have hz : z ∈ jetDomain p e := jetDomain_pair hx hy.1.2
  have hh : ‖y-z‖ = |x.fst-y.fst| := by
    change ‖par y.fst y.snd - par x.fst y.snd‖ = _
    rw [par_sub,sub_self,par_time_norm,abs_sub_comm]
  have ht := q.time_recovery hx.1 hy.1
  have hu : ‖g x - g z‖ ≤ (1+U*e⁻¹)*‖g x-g y‖ := by
    rw [add_mul,one_mul,mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g y) _).trans
      (add_le_add le_rfl ((q.lift_lip hy hz).trans ?_))
    rw [hh]
    exact mul_le_mul_of_nonneg_left ht (q.lift_cost_pos hx).le
  have ha : ‖x.snd-y.snd‖ ≤ L*((1+U*e⁻¹)*‖g x-g y‖) :=
    (q.label_bound hx hz rfl).trans (mul_le_mul_of_nonneg_left hu (labelCost_pos _ _ _ _ _ q.cost).le)
  have hd : ‖x-y‖ ≤ |x.fst-y.fst| + ‖x.snd-y.snd‖ :=
    norm_par_le (x.fst-y.fst) (x.snd-y.snd)
  refine hd.trans ((add_le_add ht ha).trans_eq ?_)
  unfold liftInverseCost L U g
  ring

theorem bilip : BiLip (chartCost p l b C M e H N E₀) (lift n (S.m e n).ψ) (jetDomain p e) := by
  intro x hx y hy
  exact ⟨(q.lower_lip hx hy).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_max_right _ _)) (norm_nonneg _)),(q.lift_lip hx hy).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩

end RecoveryPlan

end FoldManifolds
