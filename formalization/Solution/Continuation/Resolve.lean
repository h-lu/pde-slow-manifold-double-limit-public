module
public import Solution.Continuation.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform inverse estimates for all homotopy parameters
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

def bandLoss (p : Data) (j : ℕ) (D : ℝ) := 1 + D^4*(1+(rowDecay p j)⁻¹)

include g₀ in
theorem BandGate.residual_charge {W : Path} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ t ∈ stepInterval p e, ‖W t‖ ≤ forceLip p l b C * a) :
    let U := (1+(rowDecay p j)⁻¹)*a
    Charge p e j (D₀^12*U) (D₀^12*(rowDecay p j*U)) (0 + D₀^12*(rowDecay p j*U)) W := by
  intro U
  have hr := rowDecay_pos p g₀.row
  have hl := g₀.lip
  have hd := g₀.pos
  have h₁ : a ≤ U := le_mul_of_one_le_left ha (le_add_of_nonneg_right (by positivity))
  have h₂ : a ≤ rowDecay p j * U := by
    unfold U
    rw [← mul_assoc,mul_add,mul_inv_cancel₀ hr.ne',mul_one]
    exact le_mul_of_one_le_left ha (le_add_of_nonneg_left hr.le)
  have h₃ : timeSpan p e * (forceLip p l b C * a) ≤ D₀^12*(rowDecay p j*U) := by
    have hx := mul_le_mul g₀.span_le (mul_le_mul_of_nonneg_right g₀.lip_le ha)
      (mul_nonneg hl ha) hd.le
    rw [← mul_assoc D₀,← sq] at hx
    exact hx.trans ((g₀.pow_mono ha (by decide : 2 ≤ 12)).trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  rw [zero_add]
  exact (Charge.uniform (by positivity) hf).mono
    (mul_le_mul (g₀.lip_le.trans (g₀.raise (by decide))) h₁ ha (by positivity)) h₃ h₃

include h he g₀ hr hn

theorem DiagonalTest.resolve (hτ : τ ∈ stepInterval p e)
    (hz : ContinuousOn Z (stepInterval p e)) (hz' : ∀ t ∈ stepInterval p e, fluc n (Z t))
    (a : ℝ) :
    ResolventBound (bandMap g₀.span n τ j Z a) (bandLoss p j D₀) := by
  have hl := g₀.lip
  have hd := g₀.pos
  have hr' := rowDecay_pos p g₀.row
  refine ⟨by unfold bandLoss; positivity,
    ⟨_,mul_nonneg (norm_nonneg (mixedCL g₀.span g₀.zero τ j)) hl,h.bandMap_lip he g₀ hz n τ a⟩,fun θ hθ v w => ?_⟩
  let T := bandMap g₀.span n τ j Z a
  let d := resolventMap T θ v - resolventMap T θ w
  let U := (1+(rowDecay p j)⁻¹)*‖d‖
  have hu : 0 ≤ U := by unfold U; positivity
  obtain ⟨F,W,hF,hW,hW',hv⟩ := h.bandMap_difference he g₀ hn hτ hz hz' a θ v w
  let X := mixedInverse p e τ j 0 F
  have hx : Continuous X := linearMixed_continuous _ _ _ _ _ _ _ hF
  let A := θ • (fun r => incForce p n e τ j r (W r) (X r))
  have hA := (hr.nonlinear h he g₀ hn hW hW' hx.continuousOn τ).scale g₀.one hθ
  have hB (r) (ht : r ∈ stepInterval p e) : ‖(F-A) r‖ ≤ forceLip p l b C*‖d‖ := by
    have h₁ : F r = θ • incForce p n e τ j r (W r) (X r + projectFluc n (d ⟨r,ht⟩)) :=
      (hv ⟨r,ht⟩).2
    rw [Pi.sub_apply,h₁,show A r = θ • incForce p n e τ j r (W r) (X r) from rfl,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
      ((h.inc_control he g₀ ht n τ (W r) _ _).1.trans ?_)
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left ((projectFluc_norm _ _).trans (d.norm_coe_le_norm _)) hl
  have h₁ : BandFeedback p e j (forceLip p l b C) (remoteBase p l b C e) D₀ X
      (F-(F-A)) := by rw [sub_sub_cancel]; exact hA
  obtain ⟨_,_,hc⟩ := h₁.drive g₀ hτ hF rfl hu le_rfl
    (by rw [abs_zero,add_zero]; positivity) (g₀.residual_charge (norm_nonneg d) hB)
  apply (ContinuousMap.norm_le _ (by unfold bandLoss; positivity)).mpr
  intro t
  rw [(hv t).1]
  refine (norm_add_le _ _).trans ((add_le_add (d.norm_coe_le_norm t)
    (hc.uniform g₀ t.property)).trans_eq ?_)
  change ‖d‖ + D₀^4 * U = bandLoss p j D₀ * ‖d‖
  unfold bandLoss U; ring

end FoldManifolds
