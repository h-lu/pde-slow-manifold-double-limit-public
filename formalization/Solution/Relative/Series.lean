module
public import Solution.Relative.LowJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative label error for the full chart, including the infinite series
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

namespace LowJet
variable (q : LowJet p n e f F x u T)
  (g : ChainGate p l b C M e H N (2*p.r)) (h : ForceJets p l K b C M)
include q g h

theorem centered (hr : J p e ≤ r) :
    ‖fderiv ℝ (centeredPrefix p n e f r) x u -
      fderiv ℝ (centeredPrefix p n e f (J p e)) x u‖ ≤
      rowSumCost p*(columnCost N*(2*T))*logLoss p (J p e) := by
  have hv (j : ℕ) (hj : j ∈ Ico (J p e) r) := q.column g h hj.1
    (q.estimate g h hj.1) (wide_step q.domain.1)
  have hh := ResponseColumn.remainder h.order h.length g.parameter.1 (J_pos p e)
    g.assembly.exp_nn (mul_nonneg zero_le_two q.pos) (.const_zero (J p e) r) hv
  rw [← obs_self p (fderiv _ _ _ _ - _),q.jets.block_eq q.domain.1 le_rfl (J_pos p e) hr,
    q.edge g h,add_zero]
  rwa [mul_zero,mul_zero,add_zero] at hh

end LowJet

theorem JetPlan.low_cost (q : JetPlan p l n K b C M e H N E₀ S) :
    2*rowSumCost p * columnCost N ≤ tailJetCost p l b C M H N E₀ := by
  have hh := edgeCost_nn q.force.length q.force.entry q.chain.initial.pos
  have hs : 2 ≤ prefixJetCost p l b C M H N E₀ := by
    unfold prefixJetCost
    linarith only [q.cost,hh,q.chain.assembly.uniform]
  unfold tailJetCost
  linarith only [mul_le_mul_of_nonneg_left hs
    (mul_nonneg (rowSumCost_pos p).le q.chain.assembly.exp_nn),hh]

theorem JetPlan.low_series (q : JetPlan p l n K b C M e H N E₀ S)
    (hs : LowJet p n e (S.m e n) F x u T) :
    ‖fderiv ℝ (remainder p n e (S.m e n) (J p e)) x u‖ ≤
      tailJetCost p l b C M H N E₀ * logLoss p (J p e) * T := by
  have hx := hs.domain
  obtain ⟨hc,ht⟩ := q.smooth
  rw [remainder_formula,fderiv_sub ((hc _ hx).differentiableAt one_ne_zero)
    ((hs.jets.centered_smooth hx.1 _).differentiableAt one_ne_zero),sub_apply]
  have ha : Continuous (fun A : D →L[ℝ] E => A u) := continuous_id'.clm_apply continuous_const
  have hu := ((ha.tendsto _).comp (ht.tendsto_at hx)).sub_const
    (fderiv ℝ (centeredPrefix p n e (S.m e n) (J p e)) x u)
  refine le_of_tendsto hu.norm ?_
  filter_upwards [eventually_ge_atTop (J p e)] with r hr
  refine (hs.centered q.chain q.force hr).trans ?_
  linarith only [mul_le_mul_of_nonneg_right q.low_cost
    (mul_nonneg (logLoss_pos p (J_pos p e)).le hs.pos)]

theorem RecoveryPlan.relative (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
    {D₀ : ℝ} (hb : StartingCut p e (forceLip p l b C) D₀) (hx : x ∈ jetDomain p e)
    (hv : high p e (clip n v) = 0) :
    let W := Real.exp (barrierExponent p (forceLip p l b C)/e)
    let f := S.m e n
    ‖fderiv ℝ (remainder p n e f (J p e)) x (par 0 v)‖ ≤
      tailJetCost p l b C M H N E₀ * logLoss p (J p e) *
        (W*‖fderiv ℝ (starterMap p n e f) x (par 0 v)‖) := by
  intro W f
  obtain ⟨F,hF⟩ := q.wide.jets q.base.smooth q.force q.chain
  refine q.low_series (F := F) ⟨hF,hx,rfl,hv,mul_nonneg (Real.exp_pos _).le (norm_nonneg _),?_⟩
  intro t ht
  rw [hF.first q.base.smooth hx.1 ht]
  exact q.seed.weighted_column q.entrance q.force.toCutDomain q.root q.chain.parameter
    (q.chain.initial.parameter.2.trans (by norm_num)) hb q.base.smooth hx.1.2 (wide_step hx.1) ht v

end FoldManifolds
