module
public import Solution.Continuation.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving the distinguished datum from zero to an arbitrary observation time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

theorem Mixed.move_time (hy : Mixed p n e τ j a Z Y) (s : ℝ) :
    Mixed p n e s j ((Y s).snd j) Z Y := ⟨rfl,hy.2⟩

theorem OneStep.zero_rest (ho : OneStep p n e U U₀) (hb : 0 < p.b) (hh : 1/2 < p.h)
    (he : 0 < e) (hj : J p e ≤ j) (hn : keeps n j)
    (hc : ContinuousOn Z (stepInterval p e)) (hz : ∀ t ∈ stepInterval p e, fluc n (Z t))
    (hy : Mixed p n e τ j a Z Y) (ht : t ∈ stepInterval p e) :
    let W := tilting p e 0 j Y
    ‖W t - selectedSlow j (W t)‖ ≤ U * rowDecay p j * |(Y 0).snd j| := by
  obtain ⟨Z',_,hu,hb'⟩ := ho 0 (left_mem_Icc.mpr (by unfold horizon; positivity)) j hj hn Z hc hz
    ((Y 0).snd j)
  dsimp only [tilting]
  rw [hu Y (hy.move_time 0) ht]
  have h₁ := ((hb' t ht).2 p.h ⟨by linarith,le_rfl⟩).2
  simpa only [obs_self,sub_self,zero_div,Real.rpow_zero,one_mul] using! h₁

include he g₀ h

theorem ForceJets.slow_from (hc : ContinuousOn Z (stepInterval p e)) (hτ : τ ∈ stepInterval p e)
    (hy : Mixed p n e τ j a Z Y)
    (hU : 0 ≤ U) (hu : ∀ t ∈ stepInterval p e,
      ‖tilting p e 0 j Y t - selectedSlow j (tilting p e 0 j Y t)‖ ≤ U) :
    |(Y 0).snd j| ≤ 2*(|tilt p e 0 j τ * a| +
      timeSpan p e*(e*forceLip p l b C*U))*strongStep p l b C := by
  obtain ⟨F,hF,hi,hf⟩ := (hy.move_time 0).formula h.toCutDomain he g₀.zero hc
  have h₁ := ((mixedInverse_iff g₀.zero hF).mp hi).2 j
  have h₂ := h₁.2
  rw [slowGap,sub_self] at h₂
  let W := tilting p e 0 j Y
  have h₃ : (W τ).snd j = tilt p e 0 j τ * a := by
    simp only [W,tilting,WithLp.smul_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hy.1]
  have hw := (slowRow j).continuous.comp_continuousOn
    (tilting_continuous p e 0 j hy.continuous)
  have hr (r) (ht : r ∈ stepInterval p e) : (W r).snd j =
      response 0 τ (tilt p e 0 j τ*a) (fun t => (F t).snd j) r := by
    rw [← h₃]
    exact h₂.between ((slowRow j).continuous.comp hF).continuousOn hτ ht
  let L := forceLip p l b C
  have hp := he.1
  have hl : 0 ≤ L := g₀.lip
  have hd (r) (ht : r ∈ stepInterval p e) :
      |(F r).snd j| ≤ e*L*|(W r).snd j| + e*L*U := by
    have hs := (h.step_source he g₀.parameter.2 g₀.row ht
      (show p.h ∈ Icc (-p.h) p.h from ⟨by linarith [h.order],le_rfl⟩)
      n (Z r+Y r) (Z r)).scale (tilt p e 0 j r)
    rw [add_sub_cancel_left,obs_self,obs_self,← hf r ht] at hs
    have hn := norm_le_norm_sub_add (W r) (selectedSlow j (W r))
    rw [norm_selected] at hn
    rw [← mul_add]
    refine ((coord_le _ _).trans hs.2.1).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn.trans (((add_le_add (hu r ht) le_rfl)).trans_eq (add_comm _ _))) (mul_nonneg hp.le hl)
  have ht : 0 ≤ timeSpan p e := sub_nonneg.mpr g₀.span
  have h₄ := response_control hτ (k := 0) (fun _ _ => by rw [zero_mul])
    (mul_pos g₀.rate hp).le (mul_nonneg hp.le hl)
    (by unfold stepRate L; nlinarith [mul_nonneg hp.le g₀.lip])
    (mul_nonneg ht (by positivity)) (Area.constant (by positivity : 0 ≤ e*L*U) _ _)
    (v := fun r => (W r).snd j) hw hr hd g₀.zero
  have h₅ : (W 0).snd j = (Y 0).snd j := by simp [W,tilting]
  rw [← h₅]
  exact h₄.trans (mul_le_mul_of_nonneg_left
    ((expDistance_bound (mul_pos g₀.rate hp).le hτ g₀.zero).trans
      (step_time g₀.order g₀.lip g₀.parameter le_rfl).2) (by change 0 ≤ 2*(_ + timeSpan p e * (e*L*U)); positivity))

end FoldManifolds
