module
public import Solution.Continuation.Datum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous one-step bounds on the enlarged observation interval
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

def WideStep (p : Data) (n : ℕ) (e U H : ℝ) :=
  ∀ j, J p e ≤ j → keeps n j → ∀ τ ∈ stepInterval p e, ∀ Z : Path,
    ContinuousOn Z (stepInterval p e) → (∀ t ∈ stepInterval p e, fluc n (Z t)) →
    ∀ x Y, Mixed p n e τ j x Z Y → ∀ t ∈ stepInterval p e,
      let y := tilt p e τ j t • Y t
      ‖y‖ ≤ 8*H*|x| ∧ ∀ i ∈ Icc (-p.h) p.h, let d := (q p j)^((i-p.h)/2)*|x|
        ‖obs p i y‖ ≤ U*d ∧
        ‖obs p i (y - selectedSlow j y)‖ ≤ U * rowDecay p j * d

include h he in
theorem ForceJets.wide_step_bounds (ho : OneStep p n e U U₀) (hU₀ : 0 ≤ U₀)
    (hg : ∀ j ≥ J p e, BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
    (hU : 0 ≤ U) (hU' : U ≤ D₀^6) (hH : strongStep p l b C ≤ H)
    (hV : 4*strongStep p l b C*U ≤ D₀^6) (hV' : 4*strongStep p l b C*U₀ ≤ 8*H) :
    WideStep p n e (D₀^6) H := by
  intro j hj hn τ hτ Z hc hz a Y hy t ht
  have g := hg j hj
  have hp := h.entry
  have he' := he.1
  have hd := h.moving_datum he g hn ho hj hU hU' hH hc hz hτ hy
  obtain ⟨Z',_,hu,hb⟩ := ho 0 (left_mem_Icc.mpr (by unfold horizon; positivity))
    j hj hn Z hc hz ((Y 0).snd j)
  have hb' := hb t ht
  rw [← hu Y (hy.move_time 0) ht] at hb'
  let A := tilt p e τ j 0
  have ha : 0 < A := tilt_pos _ _ _ _ _
  have hw : tilt p e τ j t = A * Real.exp (e*μ p j*(t-0)) := by
    unfold tilt A slowRate
    rw [tilt,slowRate,← Real.exp_add,← mul_add]
    congr 2
    ring
  dsimp only
  rw [hw,← smul_smul]
  constructor
  · rw [norm_smul,Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left hb'.1 ha.le).trans ?_
    change A * |(Y 0).snd j| ≤ _ at hd
    linarith only [mul_le_mul_of_nonneg_left hd hU₀,
      mul_le_mul_of_nonneg_right hV' (abs_nonneg a)]
  intro i hi
  have h₁ := mul_le_mul_of_nonneg_left hd hU
  have h₂ := mul_le_mul_of_nonneg_right hV (abs_nonneg a)
  have h₃ : A * (U * |(Y 0).snd j|) ≤ D₀^6 * |a| := by
    unfold A
    linarith only [h₁,h₂]
  have hq := (Real.rpow_pos_of_pos (q_pos p j) ((i-p.h)/2)).le
  constructor
  · rw [obs_smul hi.2,norm_smul,Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left ((hb'.2 i hi).1) ha.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₃ hq]
  · rw [selectedSlow_smul,← smul_sub,obs_smul hi.2,norm_smul,Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left ((hb'.2 i hi).2) ha.le).trans ?_
    unfold rowDecay
    linarith only [mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (show 0 ≤ (j:ℝ)^(-min p.h 1) by positivity) hq)]

end FoldManifolds

