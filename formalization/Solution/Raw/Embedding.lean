module
public import Solution.Match.Physical
public import Solution.Launch.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a time and a label from the slow mean and a single time slice
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {t u T e R H K : ℝ} {g f : Chart}
  {x y v : D} {w z : W} {A : Col}

structure ClockChart (p : Data) (e T R : ℝ) (g : Chart) : Prop where
  rate : 0 < e
  length : 0 < T
  regular : ∀ x ∈ strip T R, ContDiffAt ℝ 1 g x
  mean : ∀ x ∈ strip T R, bMean (g x) = clock p e x.fst
  slices : ∃ H > 0, ∀ t ∈ Icc 0 T, ∀ w z : W, ‖w‖ < R → ‖z‖ < R →
    ‖w-z‖ ≤ H * ‖g (par t w)-g (par t z)‖

theorem par_sum (x : D) : parTime x.fst + parLabel x.snd = x := by
  rw [parTime_apply,parLabel_apply,par_add,add_zero,zero_add]; rfl

namespace ClockChart
variable (h : ClockChart p e T R g)
include h

theorem decode (hx : x ∈ strip T R) : (p.b-bMeanCL (g x))/e = x.fst := by
  change (p.b-bMean (g x))/e = _
  rw [h.mean x hx,clock,sub_sub_cancel, mul_div_cancel_left₀ _ h.rate.ne']

theorem injective : InjOn g (strip T R) := by
  intro x hx y hy he
  have ht := h.decode hx
  rw [he,h.decode hy] at ht
  obtain ⟨H,_,hh⟩ := h.slices
  have hi := hh _ hx.1 _ _ hx.2 hy.2
  rw [show par x.fst x.snd = x from rfl,← ht,show par y.fst y.snd = y from rfl,
    he,sub_self,norm_zero,mul_zero] at hi
  have hw := sub_eq_zero.mp (norm_eq_zero.mp (hi.antisymm (norm_nonneg _)))
  exact (par_sum x).symm.trans (by rw [← ht,hw,par_sum])

theorem embedding {U : Set D} (hu : U ⊆ strip T R) : IsEmbedding (U.domRestrict g) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => le_antisymm ?_ ?_,
    fun x y hxy => Subtype.ext (h.injective (hu x.2) (hu y.2) hxy)⟩
  · exact tendsto_iff_comap.mp ((h.regular _ (hu x.2)).continuousAt.comp
      continuous_subtype_val.continuousAt)
  let L := comap (U.domRestrict g) (𝓝 (g x))
  have hi : Tendsto (fun y : U => g y) L (𝓝 (g x)) := tendsto_comap
  have ht : Tendsto (fun y : U => y.val.fst) L (𝓝 x.val.fst) := by
    have hh := (tendsto_const_nhds (x := p.b) |>.sub
      (bMeanCL.continuous.continuousAt.tendsto.comp hi)).div_const e
    rw [h.decode (hu x.2)] at hh
    exact hh.congr (fun y : U => h.decode (hu y.2))
  have hv : Tendsto (fun y : U => g (par y.val.fst x.val.snd)) L (𝓝 (g x)) := by
    have ha := (parTime.continuous.continuousAt.tendsto.comp ht).add
      (tendsto_const_nhds (x := parLabel x.val.snd))
    rw [par_sum] at ha
    exact ((h.regular _ (hu x.2)).continuousAt.tendsto.comp ha).congr
      (fun y : U => by
        change g (parTime y.val.fst + parLabel x.val.snd) = _
        rw [parTime_apply,parLabel_apply,par_add,add_zero,zero_add])
  obtain ⟨H,_,hh⟩ := h.slices
  have hw : Tendsto (fun y : U => y.val.snd) L (𝓝 x.val.snd) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hd := (hi.sub hv).norm.const_mul H
    rw [sub_self,norm_zero,mul_zero] at hd
    exact squeeze_zero (fun _ => norm_nonneg _) (fun y =>
      hh _ (hu y.2).1 _ _ (hu y.2).2 (hu x.2).2) hd
  have hf := (parTime.continuous.continuousAt.tendsto.comp ht).add
    (parLabel.continuous.continuousAt.tendsto.comp hw)
  rw [par_sum] at hf
  exact tendsto_id'.mp (tendsto_subtype_rng.mpr (hf.congr
    (fun y : U => par_sum y.val)))

end ClockChart

end FoldManifolds
