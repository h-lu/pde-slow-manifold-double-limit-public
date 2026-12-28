module
public import Solution.JetSum.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common open domain and uniform C¹ convergence without rank restrictions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

def jetDomain (p : Data) (e : ℝ) :=
  wideSet p e ∩ {x : D | past p e/2 < x.fst ∧ p.b/(4*e) < last p e - x.fst}

theorem jetDomain_open (p : Data) (e : ℝ) : IsOpen (jetDomain p e) :=
  (wide_open p e).inter ((isOpen_lt continuous_const timeCL.continuous).inter
    (isOpen_lt continuous_const (continuous_const.sub timeCL.continuous)))

theorem jetDomain_mem (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e)
    (hx : x ∈ timeBox 0 (horizon p e) (2*p.r)) : x ∈ jetDomain p e := by
  have hl := (past_bounds p hh e).2
  have hu : p.b/(4*e) < last p e-x.fst := by
    refine lt_of_lt_of_le ?_ (sub_le_sub_left hx.1.2 _)
    unfold last horizon
    field_simp; linarith
  have h₀ := hx.1.1
  exact ⟨⟨⟨by linarith,by linarith [show 0 < p.b/(4*e) by positivity]⟩,hx.2⟩,by linarith,hu⟩

structure JetPlan (p : Data) (l n : ℕ) (K b C M e H N E₀ : ℝ) (S : Family) : Prop where
  force : ForceJets p l K b C M
  chain : ChainGate p l b C M e H N (2*p.r)
  cost : 0 ≤ E₀
  base : StarterBounds p S n e E₀
  wide : WideSteps p n e (S.m e n)

namespace JetPlan
variable (q : JetPlan p l n K b C M e H N E₀ S)
include q

theorem price_nn : 0 ≤ tailJetCost p l b C M H N E₀ := by
  have := q.chain.assembly.exp_nn
  have := q.chain.assembly.uniform
  have := rowSumCost_pos p
  have := q.cost
  have := edgeCost_nn q.force.length q.force.entry q.chain.initial.pos
  unfold tailJetCost prefixJetCost
  positivity

theorem hh : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [q.force.order],le_rfl⟩

theorem all_time (hx : x ∈ jetDomain p e) : ClockBudget p l b C e x.fst (allTimeCost p l b C e) :=
  allTime_budget q.force.toCutDomain q.chain.parameter.1 hx.2.1.le

theorem block (hx : x ∈ jetDomain p e) (hi : i ∈ Icc (-p.h) p.h)
    (hc : ClockBudget p l b C e x.fst L) (hm : J p e ≤ m) (hr : m ≤ r) (u : D) :
    ‖obs p i (fderiv ℝ (centeredPrefix p n e (S.m e n) r) x u -
      fderiv ℝ (centeredPrefix p n e (S.m e n) m) x u)‖ ≤
      tailJetCost p l b C M H N E₀ * directionNorm p i L u * logLoss p m := by
  obtain ⟨F,hF⟩ := q.wide.jets q.base.smooth q.force q.chain
  have hs := q.base.jet_size q.cost hF hx.1 hi hc u
  exact (JetStrip.mk hs hF q.cost hx.1 hx.2.2.le hi).centered_bound q.chain q.force hm hr

theorem block_op (hx : x ∈ jetDomain p e) (hm : J p e ≤ m) (hr : m ≤ r) :
    ‖fderiv ℝ (centeredPrefix p n e (S.m e n) r) x - fderiv ℝ (centeredPrefix p n e (S.m e n) m) x‖ ≤
      tailJetCost p l b C M H N E₀ * (allTimeCost p l b C e+1) * logLoss p m := by
  have ha := q.all_time hx
  have hL := zero_le_one.trans ha.one
  have hp := q.price_nn
  have hh := logLoss_pos p ((J_pos p e).trans_le hm)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hd := q.block hx q.hh ha hm hr u
  rw [obs_self] at hd
  rw [sub_apply]
  exact hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (directionNorm_le le_rfl hL u) hp) hh.le).trans_eq (by ring))

theorem smooth :
    (∀ x ∈ jetDomain p e, ContDiffAt ℝ 1 (centeredLimit p n e (S.m e n)) x) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (centeredPrefix p n e (S.m e n) j))
        (fderiv ℝ (centeredLimit p n e (S.m e n))) atTop (jetDomain p e) := by
  obtain ⟨F,hF⟩ := q.wide.jets q.base.smooth q.force q.chain
  apply smooth_limit (jetDomain_open p e) (fun j _ hx => hF.centered_smooth hx.1 j)
    (fun _ hx => q.chain.centered_limit q.force.toCutDomain q.wide hx.1)
  have ht := (logLoss_limit q.force.order).const_mul
    (tailJetCost p l b C M H N E₀*(allTimeCost p l b C e+1))
  rw [mul_zero] at ht
  exact uniform_of_block_bound ht (J p e) (fun _ hm _ hr _ hx => q.block_op hx hm hr)

end JetPlan

end FoldManifolds

