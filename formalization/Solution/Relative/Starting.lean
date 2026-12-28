module
public import Solution.Relative.Cut
public import Solution.Recovery.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted comparison at any time along a starting solution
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

def barrierExponent (p : Data) (L : ℝ) := barrierRate p L*(3*p.b+1)

theorem barrierRate_le (p : Data) (hl : 0 ≤ L) : L ≤ barrierRate p L := by
  unfold barrierRate barrierWidth
  linarith [sq_nonneg L,sq_nonneg (rootFluxLip p)]

theorem CutDomain.barrier_span (h : CutDomain p l K b C) (he : 0 < e) (he' : e ≤ 1)
    (hl : 0 ≤ L) : barrierRate p L * stepLength p e ≤ barrierExponent p L/e := by
  rw [le_div_iff₀ he,mul_assoc,barrierExponent]
  apply mul_le_mul_of_nonneg_left _ (hl.trans (barrierRate_le p hl))
  rw [stepLength,last,sub_mul,div_mul_cancel₀ _ he.ne']
  linarith only [he',mul_le_mul_of_nonneg_right (past_bounds p h.order e).1 he.le]

namespace Starter
variable (hf : Starter p n e A k f) (hg : EntranceData p n k)
  (h : CutDomain p l K b C) (hr : RootDomain p δ) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
  (hb : StartingCut p e (forceLip p l b C) H)
include hf hg h hr he he' hb

theorem weighted (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r) (hτ : τ ∈ stepInterval p e)
    (ht : t ∈ stepInterval p e) :
    pastWeight p e τ (J p e-1) t * ‖started p n e f w t - started p n e f v t‖ ≤
      Real.exp (barrierExponent p (forceLip p l b C)/e) *
        ‖started p n e f w τ - started p n e f v τ‖ := by
  obtain ⟨hy,h₁⟩ := hf.lift hw
  obtain ⟨hz,h₂⟩ := hf.lift hv
  have h₀ := h.barrier_span he.1 he' h.lip_nonneg
  have hL := barrierRate_le p h.lip_nonneg
  rcases le_total τ t with hle|hle
  · rw [pastWeight_future p he.1.le _ hle,one_mul]
    refine (h.forward_depend he hy hz hτ ⟨hle,ht.2⟩).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hL ?_).trans h₀)) (norm_nonneg _))
    exact sub_nonneg.mpr (ht.1.trans ht.2)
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
  refine (mul_le_mul_of_nonneg_left hh (tilt_pos _ _ _ _ _).le).trans ?_
  rw [← mul_assoc,tilt,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hd : τ-t ≤ stepLength p e := sub_le_sub hτ.2 ht.1
  linarith only [mul_le_mul_of_nonneg_right hb.excess (sub_nonneg.mpr hle),
    mul_le_mul_of_nonneg_left hd (h.lip_nonneg.trans hL),h₀]

end Starter

end FoldManifolds

