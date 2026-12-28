module
public import Solution.Variation.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the tilted increment and its residual
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}
variable {d P : ℝ} {Y Z F G : Path} {v : ℝ → ℝ}

theorem selectedSlow_smul (j : ℕ) (a : ℝ) (x : E) :
    selectedSlow j (a • x) = a • selectedSlow j x := by
  apply pt_ext
  · exact (smul_zero a).symm
  · change (a • x.snd) j • axis j = a • x.snd j • axis j
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_smul]

structure TiltBounds (p : Data) (e τ : ℝ) (j : ℕ) (H D d : ℝ) (Y : Path) : Prop where
  size : d ∈ Icc 0 1
  strong : ∀ t ∈ stepInterval p e, tilt p e τ j t * ‖Y t‖ ≤ 8*H*d
  rest : ∀ t ∈ stepInterval p e,
    tilt p e τ j t * ‖Y t - selectedSlow j (Y t)‖ ≤ D^6*rowDecay p j*d

theorem CutDomain.tilt_bounds (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
    (hτ : τ ∈ stepInterval p e) (hz : ContinuousOn Z (stepInterval p e))
    (hy : Mixed p n e τ j a Z Y) (ha : |a| ≤ 1) : TiltBounds p e τ j H D |a| Y := by
  have hb (r) (hr : r ∈ stepInterval p e) := h.mixed_estimate he g hτ hz hy hr
  refine ⟨⟨abs_nonneg _,ha⟩,fun t ht => ?_,fun t ht => ?_⟩
  · rw [← Real.norm_of_nonneg (tilt_pos p e τ j t).le,← norm_smul]
    exact (hb _ ht).1
  · have h₀ := ((hb _ ht).2 p.h ⟨by linarith [h.order],le_rfl⟩).2
    let T := tilt p e τ j t
    change ‖obs p p.h (T • Y t - selectedSlow j (T • Y t))‖ ≤ _ at h₀
    rwa [obs_self,selectedSlow_smul,← smul_sub,norm_smul,Real.norm_of_nonneg
      (show 0 ≤ T from (tilt_pos _ _ _ _ _).le),sub_self,zero_div,Real.rpow_zero,one_mul] at h₀

def slowCharge (p : Data) (l : ℕ) (b C M H : ℝ) :=
  (3*p.b+1)*(jacLip p l b C M*(8*H))

/-- One step with all local constants charged at the smaller exponent. -/
structure ShiftGate (p : Data) (l : ℕ) (b C M e : ℝ) (j : ℕ) (H D : ℝ) : Prop extends
    StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D where
  span_le : timeSpan p e ≤ D
  full_le : 2*fullLip p l b C ≤ D
  jac_le : jacLip p l b C M ≤ D
  shift_le : shiftRemote p l b C M ≤ D
  factor_le : remoteFactor p e ≤ D
  strong_le : 8*H ≤ D
  slow_le : slowCharge p l b C M H ≤ D

theorem ShiftGate.slow_time (g : ShiftGate p l b C M e j H D) :
    timeSpan p e * e ≤ 3*p.b + 1 := by
  rw [timeSpan,last,sub_mul,div_mul_cancel₀ _ g.ep.ne']
  linarith [g.parameter.2,mul_le_mul_of_nonneg_right (past_bounds p g.order e).1 g.ep.le]

theorem ShiftGate.span_nn (g : ShiftGate p l b C M e j H D) : 0 ≤ timeSpan p e :=
  sub_nonneg.mpr g.span

theorem ShiftGate.slow_nn (g : ShiftGate p l b C M e j H D) (h : ForceJets p l K b C M) :
    0 ≤ slowCharge p l b C M H := by
  have := h.entry
  have := h.jacLip_nn
  have := zero_le_one.trans g.H_one
  unfold slowCharge
  positivity

end FoldManifolds
