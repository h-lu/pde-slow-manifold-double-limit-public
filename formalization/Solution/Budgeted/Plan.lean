module
public import Solution.Budgeted.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth limits of the centered prefixes for each fixed parameter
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

structure BandPlan (p : Data) (l n : ℕ) (K b C M e H N E₀ : ℝ) (S : Family) : Prop where
  force : ForceJets p l K b C M
  chain : BandChain p l b C M e H N (2*p.r)
  cost : 0 ≤ E₀
  base : StarterBounds p S n e E₀
  wide : WideSteps p n e (S.m e n)

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N E₀ S)
include q

theorem price_nn : 0 ≤ bandTail p l b C M H N E₀ := by
  have := q.chain.assembly.exp_nn
  have := q.chain.assembly.uniform
  have := rowSumCost_pos p
  have := q.cost
  have := edgeCost_nn q.force.length q.force.entry q.chain.initial.pos
  unfold bandTail prefixJetCost
  positivity

theorem hh : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [q.force.order],le_rfl⟩

theorem all_time (hx : x ∈ jetDomain p e) : ClockBudget p l b C e x.fst (allTimeCost p l b C e) :=
  allTime_budget q.force.toCutDomain q.chain.parameter.1 hx.2.1.le

theorem block (hx : x ∈ jetDomain p e) (hi : i ∈ Icc (-p.h) p.h)
    (hc : ClockBudget p l b C e x.fst L) (hm : J p e ≤ m) (hr : m ≤ r) (u : D) :
    ‖obs p i (fderiv ℝ (centeredPrefix p n e (S.m e n) r) x u -
      fderiv ℝ (centeredPrefix p n e (S.m e n) m) x u)‖ ≤
      bandTail p l b C M H N E₀ * directionNorm p i L u * logLoss p m := by
  obtain ⟨F,hF⟩ := q.wide.band_jets q.base.smooth q.force q.chain
  have hs := q.base.jet_size q.cost hF hx.1 hi hc u
  exact (JetStrip.mk hs hF q.cost hx.1 hx.2.2.le hi).band_centered_bound q.chain q.force hm hr

theorem block_op (hx : x ∈ jetDomain p e) (hm : J p e ≤ m) (hr : m ≤ r) :
    ‖fderiv ℝ (centeredPrefix p n e (S.m e n) r) x - fderiv ℝ (centeredPrefix p n e (S.m e n) m) x‖ ≤
      bandTail p l b C M H N E₀ * (allTimeCost p l b C e+1) * logLoss p m := by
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
  obtain ⟨F,hF⟩ := q.wide.band_jets q.base.smooth q.force q.chain
  apply smooth_limit (jetDomain_open p e) (fun j _ hx => hF.centered_smooth hx.1 j)
    (fun _ hx => q.chain.centered_limit q.wide hx.1)
  have ht := (logLoss_limit q.force.order).const_mul
    (bandTail p l b C M H N E₀*(allTimeCost p l b C e+1))
  rw [mul_zero] at ht
  exact uniform_of_block_bound ht (J p e) (fun _ hm _ hr _ hx => q.block_op hx hm hr)

end BandPlan


end FoldManifolds

