module
public import Solution.Damped.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Starting variations with an extra weight on both sides of the sample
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

namespace Starter
variable (hf : Starter p n e A k f) (hg : EntranceData p n k)
  (h : CutDomain p l K b C) (hr : RootDomain p δ) (he : e ∈ Ioc 0 p.b)
  (hb : StartingCut p e (forceLip p l b C) H)
include hf hg h hr he hb

theorem damped (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r) (hτ : τ ∈ stepInterval p e)
    (ht : t ∈ stepInterval p e) :
    (pulse (barrierRate p (forceLip p l b C)) τ t * pastWeight p e τ (J p e-1) t) * ‖started p n e f w t - started p n e f v t‖ ≤
      ‖started p n e f w τ - started p n e f v τ‖ := by
  obtain ⟨hy,h₁⟩ := hf.lift hw
  obtain ⟨hz,h₂⟩ := hf.lift hv
  have hL := barrierRate_le p h.lip_nonneg
  rcases le_total τ t with hle|hle
  · rw [pastWeight_future p he.1.le _ hle,mul_one]
    have hu := (hy.evolution.difference hz.evolution).restrict hτ.1 hτ.2 le_rfl
    have ha := hu.gain he.1.le h.lip_nonneg (fun r hr' => by
      have hi := h.lipschitz he (show r ∈ stepInterval p e from ⟨hτ.1.trans hr'.1,hr'.2⟩)
        (s := p.h) ⟨by linarith [h.order],le_rfl⟩ n
        (started p n e f w r) (started p n e f v r)
      rwa [obs_self,obs_self] at hi) (show t ∈ Icc τ (last p e) from ⟨hle,ht.2⟩)
    refine (mul_le_mul_of_nonneg_left ha
      (pulse_pos _ _ _).le).trans ?_
    rw [← mul_assoc,pulse,← Real.exp_add,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hle)]))
  obtain ⟨hw',hw₀⟩ := activeLow_mem n e hw
  obtain ⟨hv',hv₀⟩ := activeLow_mem n e hv
  have ha := hy.evolution.difference hz.evolution
  have hh := ha.barrier_backward hb.barrier h.lip_nonneg (fun r hr' => by
    have hs := h.lipschitz he hr' (s := p.h) ⟨by linarith [h.order],le_rfl⟩ n
      (started p n e f w r) (started p n e f v r)
    rw [obs_self,obs_self] at hs
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hs _) he.1.le (by
      rw [Pi.sub_apply,h₁,h₂]
      filter_upwards [hr.seed_level hg he.1.le hw' hv' hw₀ hv₀ A] with m hm
      exact hm.trans (mul_le_mul_of_nonneg_right hb.initial (mass_nonneg m _)))
    (show t ∈ Icc (past p e) τ from ⟨ht.1,hle⟩) hτ.2
  rw [pastWeight_past p he.1.le _ hle]
  refine (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (pulse_pos _ _ _).le (tilt_pos _ _ _ _ _).le)).trans ?_
  rw [← mul_assoc,pulse,tilt,← Real.exp_add,← Real.exp_add,abs_of_nonpos (sub_nonpos.mpr hle)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hb.excess (sub_nonneg.mpr hle)]))

end Starter

theorem Starter.damped_column (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (h : CutDomain p l K b C) (hr : RootDomain p δ) (he : e ∈ Ioc 0 p.b)
    (hb : StartingCut p e (forceLip p l b C) H) (hs : StartSmooth p n e f)
    (hw : ‖w‖ < 2*p.r) (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e) (v : W) :
    (pulse (barrierRate p (forceLip p l b C)) τ t * pastWeight p e τ (J p e-1) t) *
        ‖fderiv ℝ (starterMap p n e f) (par t w) (par 0 v)‖ ≤
      ‖fderiv ℝ (starterMap p n e f) (par τ w) (par 0 v)‖ := by
  have slope (s) (hs' : s ∈ stepInterval p e) :=
    (label_chain ((hs _ hs' _ hw).differentiableAt one_ne_zero) v).tendsto_slope_zero_right.norm
  have hc : ContinuousAt (fun a : ℝ => ‖w+a • v‖) 0 := by fun_prop
  refine le_of_tendsto_of_tendsto ((slope _ ht).const_mul _) (slope _ hτ) ?_
  filter_upwards [(hc.eventually (gt_mem_nhds (by simpa using hw))).filter_mono
    nhdsWithin_le_nhds] with a ha
  simp only [par_fst,par_snd,add_zero,zero_smul,zero_add,norm_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.damped hg h hr he hb ha hw hτ ht) (norm_nonneg _)


end FoldManifolds
