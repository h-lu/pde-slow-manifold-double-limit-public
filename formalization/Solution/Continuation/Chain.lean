module
public import Solution.Continuation.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All mixed estimates for one rank threshold and one budget
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l j n : ℕ} {e K b C M H D R c C₀ C₁ ζ T : ℝ}

theorem BandChain.step (g : BandChain p l b C M e H D R) (n : ℕ) :
    WideStep p n e (D^6) H := g.wide n

theorem WideStep.one_step (hw : WideStep p n e (D^6) H)
    (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hg : ∀ j ≥ J p e, BandColumn p l b C M e j H D)
    (hr : ∀ j ≥ J p e, keeps n j → DiagonalTest p n e j (D^6)) :
    OneStep p n e (D^6) (8*H) := by
  intro τ hτ j hj hn Z hc hz a
  have g := hg j hj
  obtain ⟨Y,hY,hu⟩ := (hr j hj hn).solve h he g.toBandGate hn (g.observe hτ) hc hz a
  exact ⟨Y,hY,hu,hw j hj hn τ (g.observe hτ) Z hc hz a Y hY⟩

theorem BandColumn.tilt_bounds {τ a : ℝ} {Z Y : Path}
    (g : BandColumn p l b C M e j H D) (hw : WideStep p n e (D^6) H)
    (hj : J p e ≤ j) (hn : keeps n j) (hτ : τ ∈ stepInterval p e)
    (hz : ContinuousOn Z (stepInterval p e)) (hf : ∀ t ∈ stepInterval p e, fluc n (Z t))
    (hy : Mixed p n e τ j a Z Y) (ha : |a| ≤ 1) : TiltBounds p e τ j H D |a| Y := by
  have hb (r) (hr : r ∈ stepInterval p e) := hw j hj hn τ hτ Z hz hf a Y hy r hr
  refine ⟨⟨abs_nonneg _,ha⟩,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← Real.norm_of_nonneg (tilt_pos p e τ j t).le,← norm_smul]
    exact (hb _ ht).1
  · have h₀ := ((hb _ ht).2 p.h ⟨by linarith [g.order],le_rfl⟩).2
    rwa [obs_self,selectedSlow_smul,← smul_sub,norm_smul,Real.norm_of_nonneg
      (tilt_pos _ _ _ _ _).le,sub_self,zero_div,Real.rpow_zero,one_mul] at h₀

theorem band_assembly (hs : Separated p C₁ e) (hc : 0 ≤ C₁) (he : e ∈ Ioc 0 (1/16))
    (hb : 12*rowSumCost p ≤ bandSize C₁ e) :
    3*rowSumCost p*bandSize C₁ e^36*logLoss p (J p e) ≤ 1/4 := by
  let D := bandSize C₁ e
  have hd : 1 ≤ D := Real.one_le_exp_iff.mpr (div_nonneg (div_nonneg hc (by norm_num)) he.1.le)
  have hL := logLoss_pos p (J_pos p e)
  have hD : 0 < D := Real.exp_pos _
  have h₁ : D^60*logLoss p (J p e) ≤ 1 := by
    rw [show D^60 = Real.exp (C₁/e)^10 by rw [← bandSize_pow,← pow_mul],
      logLoss,← mul_assoc]
    exact hs.trans (pow_le_one₀ he.1.le (he.2.trans (by norm_num)))
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 37 ≤ 60)) hL.le).trans h₁
  change 3*rowSumCost p*D^36*logLoss p (J p e) ≤ 1/4
  change 12*rowSumCost p ≤ D at hb
  linarith only [h₃,mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ D^36*logLoss p (J p e))]

theorem RowFactor.mono {a b k : ℝ} {f : ℝ → ℝ}
    (h : RowFactor a b k C f) (hC : C ≤ M) : RowFactor a b k M f :=
  ⟨h.cont, fun _ h₁ _ h₂ hd => (h.cost _ h₁ _ h₂ hd).trans hC⟩

end FoldManifolds
