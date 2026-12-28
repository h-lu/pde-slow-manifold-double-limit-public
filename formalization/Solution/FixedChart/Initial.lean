module
public import Solution.FixedChart.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the entrance differential in the tested range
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
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}
variable {H₀ c₀ c₁ : ℝ}
theorem BandPlan.entrance_mem (q : BandPlan p l n K b C M e H N E₀ S)
    (hw : ‖w‖ < 2*p.r) : par 0 w ∈ jetDomain p e := by
  have := q.force.entry
  have := q.chain.parameter.1
  exact jetDomain_mem q.force.order q.force.entry q.chain.parameter.1
    ⟨⟨le_rfl,show 0 ≤ horizon p e by unfold horizon; positivity⟩,hw⟩

theorem BandPlan.entry_error (q : BandPlan p l n K b C M e H N E₀ S)
    (hw : ‖w‖ < 2*p.r) :
    entryError p n (S.crit n) (S.m e n) w =
    started p n e (S.m e n) w 0 - slowAxis (activeLow p n e w) -
      ptFast (baseLift p n (S.crit n) w) +
      remainder p n e (S.m e n) (J p e) (par 0 w) := by
  rw [entryError,q.wide.lift_start (q.entrance_mem hw).1,par_snd,par_fst,map_sub,
    show meanPath p e 0 = ptSlow (flat p.b) by simp [meanPath,FoldManifolds.clock]]
  change started p n e (S.m e n) w 0 + _ + _ + _ - _ = _
  abel

theorem BandRecovery.entry_smooth (q : BandRecovery p l n K b C M e H N E₀ δ S)
    (hw : ‖w‖ < 2*p.r) :
    ContDiffAt ℝ 1 (entryError p n (S.crit n) (S.m e n)) w :=
  ((q.smooth_lift (q.entrance_mem hw)).comp w parLabel.contDiff.contDiffAt).sub
    (((ptFast.contDiff.contDiffAt.comp w (baseLift_smooth q.entrance hw)).add
      slowAxis.contDiff.contDiffAt).add contDiffAt_const)

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N E₀ S)
include q

theorem base_clock (hx : x ∈ wideSet p e) :
    bMean (FoldManifolds.base n (S.m e n).ψ x) = FoldManifolds.clock p e x.fst := by
  have hh := q.clock hx
  simp only [lift,bMean,WithLp.add_snd,lp.coeFn_add,Pi.add_apply,pt_snd,ext_zero_apply,
    add_zero] at hh
  exact hh

theorem entrance_regular (hx : x ∈ wideSet p e) :
    RegularLevel n (S.m e n).ψ x bMean := by
  have hp := q.chain.parameter.1
  have hd : HasFDerivAt (fun y : D => FoldManifolds.clock p e y.fst)
      (0 - e • timeCL) x :=
    (hasFDerivAt_const _ _).sub (timeCL.hasFDerivAt.const_smul e)
  have he : (bMean ∘ FoldManifolds.base n (S.m e n).ψ) =ᶠ[𝓝 x]
      fun y => FoldManifolds.clock p e y.fst := by
    filter_upwards [(wide_open p e).mem_nhds hx] with y hy
    exact q.base_clock hy
  refine ⟨par (-e⁻¹) 0,clip_zero _,?_⟩
  rw [he.fderiv_eq,hd.fderiv]
  change (0:ℝ) - e * (-e⁻¹) = 1
  simp [hp.ne']

theorem observed (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :
    bMean ((S.m e n).ψ x) = FoldManifolds.clock p e x.fst ∧
    retained n ((S.m e n).ψ x) := by
  have hu : x ∈ jetDomain p e := jetDomain_mem q.force.order q.force.entry
    q.chain.parameter.1 ⟨hx.1,hx.2.2⟩
  have hh := q.base_retained hu.1
  rw [FoldManifolds.base,hx.2.1,show par x.fst x.snd = x from rfl] at hh
  exact ⟨by rw [← lift_active (S.m e n).ψ hx.2.1]; exact q.clock hu.1,hh⟩

theorem stopped_clock (ht : ∀ w ∈ ballN n p.r, (S.m e n).τ w ≤ horizon p e)
    (hx : x ∈ domain p n (S.m e n).τ) :
    bMean ((S.m e n).ψ x) = FoldManifolds.clock p e x.fst :=
  (q.observed ⟨⟨hx.2.1,hx.2.2.trans (ht _ hx.1)⟩,
    hx.1.1,by linarith [hx.1.2,norm_nonneg x.snd]⟩).1

end BandPlan

namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H N E₀ δ S)
include q

theorem entry_formula (hw : ‖w‖ < 2*p.r) (he : e ≤ 1) (v : W) :
    fderiv ℝ (entryError p n (S.crit n) (S.m e n)) w v =
      fderiv ℝ (fun z => started p n e (S.m e n) z 0) w v -
      slowAxis (activeLow p n e v) -
      ptFast (fderiv ℝ (baseLift p n (S.crit n)) w v) +
      fderiv ℝ (remainder p n e (S.m e n) (J p e)) (par 0 w) (par 0 v) := by
  have ht : 0 ∈ stepInterval p e := ⟨(past_bounds p q.force.order e).2.le,
    div_nonneg (mul_nonneg (by norm_num) q.force.entry.le) q.chain.parameter.1.le⟩
  have hf := (q.force.differentiable q.chain.parameter he (q.seed.near hw)
    (q.seed.initial q.entrance hw) ht).1.hasFDerivAt
  have hb := ((baseLift_smooth q.entrance hw).differentiableAt one_ne_zero).hasFDerivAt
  have hm := ((q.remainder_smooth (q.entrance_mem hw) (J p e)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hd := ((hf.sub (slowAxis.comp (activeLow p n e)).hasFDerivAt).sub
    (ptFast.hasFDerivAt.comp w hb)).add (hm.comp w parLabel.hasFDerivAt)
  have heq := hd.congr_of_eventuallyEq (f₁ := entryError p n (S.crit n) (S.m e n))
    (by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z hz
      exact q.entry_error hz)
  exact congrArg (fun A : W →L[ℝ] E => A v) heq.fderiv

theorem entry_derivative {d : ℝ} (h : RootStability p d R)
    (hw : ‖w‖ < p.r) (he : e ≤ 1) (he' : e ≤ p.r) (hj : (J p e:ℝ)⁻¹ ≤ e^2)
    (ht : E₀ * logLoss p (J p e) ≤ e^10) :
    ‖fderiv ℝ (entryError p n (S.crit n) (S.m e n)) w‖ ≤ entranceCost p l b C R * e := by
  have hp := q.chain.parameter.1
  have hw' : ‖w‖ < 2*p.r := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (h.entranceCost_pos q.force.toCutDomain).le hp.le)
  intro v
  have h₁ := q.root.early_derivative q.force q.chain.parameter he q.entrance q.seed hw' v
    (hj.trans (pow_le_of_le_one hp.le he (by decide : 2 ≠ 0)))
  have h₂ := h.active_error q.entrance hw hp he' hj (S.A e) v
  have h₃ := q.tail_derivative (x := par 0 w)
    ⟨⟨le_rfl,by have := q.force.entry; unfold horizon; positivity⟩,hw'⟩ le_rfl v
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (ht.trans
    (pow_le_of_le_one hp.le he (by decide : 10 ≠ 0))) (norm_nonneg _))
  rw [q.entry_formula hw' he,entranceCost,add_mul,add_mul,one_mul,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₄)
  rw [← sub_add_cancel (fderiv ℝ (fun z => started p n e (S.m e n) z 0) w v)
    (fderiv ℝ (activeSeed p n e (S.A e) (S.crit n)) w v),add_sub_assoc,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end BandRecovery



end FoldManifolds

