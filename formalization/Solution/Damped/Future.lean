module
public import Solution.Damped.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paying forward growth only on transported high labels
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

variable {R : ℝ}

namespace BandColumn

theorem scaled {U : ℝ} (hy : TiltBounds p e τ j H D d Y) (hu : 0 ≤ U) (hd : U*d ≤ 1) :
    TiltBounds p e τ j H D (U*d) (U • Y) := by
  refine ⟨⟨mul_nonneg hu hy.size.1,hd⟩,fun t ht => ?_,fun t ht => ?_⟩
  · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hu]
    linarith only [mul_le_mul_of_nonneg_left (hy.strong _ ht) hu]
  · rw [Pi.smul_apply,selectedSlow_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hu]
    linarith only [mul_le_mul_of_nonneg_left (hy.rest _ ht) hu]

variable (h : ForceJets p l K b C M) (g : BandColumn p l b C M e j H D)
  (hy : TiltBounds p e τ j H D d Y)
  (hp : 0 ≤ P) (hs : DampedLoad p l b C M e τ j Y P R F)
include h g hy hp hs

omit hp hs in
theorem damped_fast {U : ℝ} (hu : 0 ≤ U) (hd : U*d ≤ 1) (ht : t ∈ stepInterval p e) :
    (U*tilt p e τ j t) * fastSize p l b C M e j (Y t) ≤ D^8*rowDecay p j := by
  have hD := g.pos
  have hR := h.shiftRemote_nn
  have hF := remoteFactor_nn p g.ep
  have hJ := h.jacLip_nn
  have hδ := rowDecay_pos p g.row
  have h₁ : U*tilt p e τ j t * ‖Y t‖ ≤ D :=
    by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hy.strong _ ht) hu).trans ?_
      rw [mul_left_comm]
      exact (mul_le_of_le_one_right (by linarith [g.H_one]) hd).trans g.strong_le
  have h₂ : U*tilt p e τ j t * ‖Y t-selectedSlow j (Y t)‖ ≤ D^6*rowDecay p j :=
    by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hy.rest _ ht) hu).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) hd
  have ht' := mul_nonneg hu (tilt_pos p e τ j t).le
  have ha := mul_le_mul g.jac_le h₂ (by positivity) hD.le
  have hb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right g.factor_le hδ.le)
    g.shift_le hR (by positivity)) h₁ (by positivity) (by positivity)
  unfold fastSize
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ht').trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.one (by decide : 3 ≤ 7)) hδ.le
  have h₄ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
    (by positivity : 0 ≤ D^7*rowDecay p j)
  linarith only [ha,hb,h₃,h₄]

theorem futureDamped (hd' : bandFactor p e R*d ≤ 1) (ht : t ∈ stepInterval p e) (h₀ : τ ≤ t) :
    ShiftRows p e j (slowLoad p l b C M H (bandFactor p e R*d) P) (D^8*rowDecay p j*P) (F t) := by
  obtain ⟨a,ha,hb,hw⟩ := hs.bound t ht
  rw [pastWeight_future p g.ep.le _ h₀,mul_one] at hb
  let U := bandFactor p e R
  have hu : 0 < U := bandFactor_pos _ _ _
  have hb' : a ≤ U*P := by
    refine (le_mul_of_one_le_left ha (pulse_span hs.time ht hs.margin.1)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hu.le
  have hJ := h.jacLip_nn
  have hD := g.pos
  have hδ := rowDecay_pos p g.row
  have hH := zero_le_one.trans g.H_one
  have hd := hy.size.1
  have h₁ : tilt p e τ j t * sourceSize p l b C M (Y t) ≤ jacLip p l b C M * (8*H) * d := by
    rw [sourceSize]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (tilt_pos _ _ _ _ _).le).trans
      (by linarith only [mul_le_mul_of_nonneg_left (hy.strong _ ht) hJ])
  rw [← one_smul ℝ (F t)]
  apply hw.scale g.ep.le
  · rw [abs_one,one_mul,← mul_assoc]
    refine (mul_le_mul h₁ hb' ha (by positivity)).trans_eq ?_
    unfold slowLoad U
    ring
  · rw [abs_one,one_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb' ?_).trans ?_
    · have hf := remoteFactor_nn p g.ep
      have hr := h.shiftRemote_nn
      have hl := fullLip_nn p l b C
      apply mul_nonneg (tilt_pos _ _ _ _ _).le
      unfold fastSize
      positivity
    rw [← mul_assoc,mul_comm _ U,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (damped_fast h g hy hu.le hd' ht) hp

end BandColumn

end FoldManifolds
