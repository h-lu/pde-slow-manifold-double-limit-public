module
public import Solution.Continuation.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feedback of a nonlinear increment and the homotopy parameter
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

theorem BandFeedback.congr (hb : BandFeedback p e j L R D₀ Y F)
    (hg : EqOn F G (stepInterval p e)) : BandFeedback p e j L R D₀ Y G := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun k hk => ?_⟩
  · rw [← hg ht]; exact hb.total _ ht
  · rw [← hg ht]; exact hb.slow _ ht
  · obtain ⟨a,ha,hf⟩ := hb.fast _ hk
    exact ⟨a,ha,fun t ht => by rw [← hg ht]; exact hf _ ht⟩

theorem BandFeedback.scale (hb : BandFeedback p e j L R D₀ Y F)
    (hD : 1 ≤ D₀) (hθ : θ ∈ Icc (0:ℝ) 1) :
    BandFeedback p e j L R D₀ Y (θ • F) := by
  have hh : |θ| ≤ 1 := (abs_of_nonneg hθ.1).le.trans hθ.2
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun k hk => ?_⟩
  · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (hb.total _ ht)
  · rw [Pi.smul_apply,WithLp.smul_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hb.slow _ ht)
  · obtain ⟨a,ha,hf⟩ := hb.fast _ hk
    refine ⟨_,ha.scale (one_le_pow₀ hD) hθ,fun t ht => ?_⟩
    rw [Pi.smul_apply,WithLp.smul_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,
      ← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hf _ ht)

include h he g₀

theorem ForceJets.inc_control (ht : t ∈ stepInterval p e) (n : ℕ) (τ : ℝ) (w x y : E) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (x-y) (incForce p n e τ j t w x - incForce p n e τ j t w y) := by
  simpa only [obs_self] using h.inc_source he g₀.parameter.2 g₀.row ht
    (show p.h ∈ Icc (-p.h) p.h from ⟨by linarith [g₀.order],le_rfl⟩) n τ w x y

include hr hn

theorem DiagonalTest.nonlinear (hc : ContinuousOn Z (stepInterval p e))
    (hz : ∀ t ∈ stepInterval p e, fluc n (Z t)) (hy : ContinuousOn Y (stepInterval p e)) (τ : ℝ) :
    BandFeedback p e j (forceLip p l b C) (remoteBase p l b C e) D₀ Y
      (fun t => incForce p n e τ j t (Z t) (Y t)) := by
  have hs (t) (ht : t ∈ stepInterval p e) := h.inc_control he g₀ ht n τ (Z t) (Y t) 0
  simp only [sub_zero,incForce,smul_zero,add_zero,sub_self] at hs
  refine ⟨fun _ ht => (hs _ ht).1,fun t ht => ?_,fun k hk => ?_⟩
  · rw [mul_assoc]
    exact (coord_le _ _).trans (hs _ ht).2.1
  let f := fun r => (tilt p e τ j r)⁻¹ * (Y r).fst k
  have hh : ContinuousOn f (stepInterval p e) :=
    ((tilt_continuous _ _ _ _).inv₀ (fun t => (tilt_pos _ _ _ _ _).ne')).continuousOn.fun_mul
      ((fastRow k).continuous.comp_continuousOn hy)
  refine ⟨_,hr.secant h he g₀ hn hk hc hz hh,fun t ht => ?_⟩
  have h₁ := (h.inc_control he g₀ ht n τ (Z t) (Y t) (selectedFast k (Y t))).2.2 k hk
  rw [selectedSlow_remove] at h₁
  have h₂ : fastRow k (incForce p n e τ j t (Z t) (selectedFast k (Y t))) =
      secantRow p n e Z f k t * (Y t).fst k := by
    rw [incForce,selectedFast,smul_smul,map_smul,smul_eq_mul,
      h.secant_identity he ht n k Z f]
    unfold f
    rw [mul_left_comm _ (secantRow _ _ _ _ _ _ _),mul_inv_cancel_left₀ (tilt_pos _ _ _ _ _).ne']
  rw [← h₂]
  simpa only [WithLp.sub_fst,lp.coeFn_sub,Pi.sub_apply] using! h₁

end FoldManifolds
