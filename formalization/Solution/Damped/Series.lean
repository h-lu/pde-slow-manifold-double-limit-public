module
public import Solution.Damped.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative error after summation and passage to the PDE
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
variable {O U Λ Q₀ d₀ C₀ : ℝ}

namespace DampedData
variable (q : DampedData p n e f F x u T R)
  (g : BandChain p l b C M e H N (2*p.r)) (h : ForceJets p l K b C M)
include q g h

theorem centered (hr : J p e ≤ r) :
    ‖fderiv ℝ (centeredPrefix p n e f r) x u -
      fderiv ℝ (centeredPrefix p n e f (J p e)) x u‖ ≤
      rowSumCost p*(N^36*(2*T))*logLoss p (J p e) := by
  have hv (j : ℕ) (hj : j ∈ Ico (J p e) r) := q.column g h hj.1
    (q.estimate g h hj.1) (wide_step q.domain.1)
  have hh := ResponseColumn.remainder h.order h.length g.parameter.1 (J_pos p e)
    g.assembly.exp_nn (mul_nonneg zero_le_two q.pos) (.const_zero (J p e) r) hv
  rw [← obs_self p (fderiv _ _ _ _ - _),q.jets.block_eq q.domain.1 le_rfl (J_pos p e) hr,
    q.edge g h,add_zero]
  rwa [mul_zero,mul_zero,add_zero] at hh

end DampedData

theorem BandPlan.low_series (q : BandPlan p l n K b C M e H N E₀ S)
    (hs : DampedData p n e (S.m e n) F x u T R) :
    ‖fderiv ℝ (remainder p n e (S.m e n) (J p e)) x u‖ ≤
      2*rowSumCost p*N^36 * logLoss p (J p e) * T := by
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
  exact le_of_eq (by ring)

theorem BandRecovery.relative (q : BandRecovery p l n K b C M e H N E₀ δ S)
    {D₀ : ℝ} (hb : StartingCut p e (forceLip p l b C) D₀) (hx : x ∈ jetDomain p e)
    (hm : ∀ j ≥ J p e, barrierRate p (forceLip p l b C) ≤ bandWidth p e j)
    (hw : bandFactor p e (barrierRate p (forceLip p l b C))*‖activeHigh p n e x‖ ≤ 2*p.r)
    (hv : high p e (clip n v) = 0) :
    let f := S.m e n
    ‖fderiv ℝ (remainder p n e f (J p e)) x (par 0 v)‖ ≤
      2*rowSumCost p*N^36 * logLoss p (J p e) *
        ‖fderiv ℝ (starterMap p n e f) x (par 0 v)‖ := by
  intro f
  obtain ⟨F,hF⟩ := q.wide.band_jets q.base.smooth q.force q.chain
  refine q.low_series (F := F) (R := barrierRate p (forceLip p l b C)) ⟨hF,hx,rfl,hv,norm_nonneg _,
    fun j hj => ⟨q.force.lip_nonneg.trans (barrierRate_le p q.force.lip_nonneg),hm j hj⟩,hw,?_⟩
  intro t ht
  rw [hF.first q.base.smooth hx.1 ht]
  exact q.seed.damped_column q.entrance q.force.toCutDomain q.root q.chain.parameter
    hb q.base.smooth hx.1.2 (wide_step hx.1) ht v


end FoldManifolds

