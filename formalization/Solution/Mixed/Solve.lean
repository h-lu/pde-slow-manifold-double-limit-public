module
public import Solution.Mixed.Equivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique increments and simultaneous estimates at every observation order
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j n l : ℕ} {e τ x t K b C H D : ℝ} {Y Z : Path}

theorem mixMap_zero (hs : past p e ≤ last p e) (n : ℕ) (τ : ℝ) (j : ℕ) (Z : Path) :
    mixMap hs n τ j Z 0 0 = 0 := by
  have hf : stepForcing hs n τ j Z 0 = 0 := by
    funext r
    simp [stepForcing,clippedForcing,incForce]
  have hc : Continuous (stepForcing hs n τ j Z 0) := hf.symm ▸ continuous_zero
  refine ContinuousMap.ext fun t => ?_
  rw [mixMap_eval hs 0 hc,hf]
  have hg (d : ℕ → ℝ) (T : E →L[ℝ] X) :
      green d (past p e) (last p e) (T ∘ (0:Path)) t.val = 0 := by
    apply eq_of_coords
    intro k
    rw [green_apply _ t.property (T.continuous.comp continuous_zero)]
    exact response_zero t.property (edge_mem hs _) (fun r _ => by simp) _
  simp only [mixedInverse,linearMixed,hg]
  simp [pt]

theorem Mixed.weighted (h : Mixed p n e τ j x Z Y) :
    ∃ y, WeightedPath p e τ j Y y :=
  ⟨⟨fun t => tilting p e τ j Y t.val,(tilting_continuous p e τ j h.continuous).domRestrict⟩,
    fun _ => rfl⟩

theorem StepGate.strong_bound {L R : ℝ} (g : StepGate p e j L R H D)
    (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e) {w : E}
    (hw : StepBall p e j L D τ t (2*|(q p j)^((p.h-p.h)/2)*x|) (obs p p.h w)) :
    ‖w‖ ≤ 8*H*|x| := by
  simp only [sub_self,zero_div,Real.rpow_zero,one_mul,obs_self] at hw
  exact (hw.uniform g (by positivity) hτ ht).trans_eq (by ring)

theorem StepGate.weak_bound {L R i : ℝ} (g : StepGate p e j L R H D)
    (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e) (hi : i ≤ p.h) {w : E}
    (hw : StepBall p e j L D τ t (2*|(q p j)^((i-p.h)/2)*x|) (obs p i w)) :
    let d := (q p j)^((i-p.h)/2)*|x|
    ‖obs p i w‖ ≤ D^6*d ∧
    ‖obs p i (w - pt 0 (w.snd j • axis j))‖ ≤ D^6 * rowDecay p j * d := by
  intro d
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)] at hw
  have hd : 0 ≤ d := mul_nonneg (Real.rpow_pos_of_pos (q_pos _ _) _).le (abs_nonneg _)
  have hD := g.pos
  have h₁ : 8*H ≤ D^6 :=
    (mul_le_mul (show (8:ℝ) ≤ D by linarith [g.large]) g.uniform (zero_le_one.trans g.H_one)
      hD.le).trans ((sq D).symm.le.trans (pow_le_pow_right₀ g.one (by decide)))
  refine ⟨(hw.uniform g (mul_nonneg (by norm_num) hd) hτ ht).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₁ hd)),?_⟩
  change ‖obs p i (w - selectedSlow j w)‖ ≤ _
  rw [obs_sub p hi,obs_selected_comm hi]
  refine (hw.remainder g (mul_nonneg (by norm_num) hd) ht).trans ?_
  have hb := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ D by linarith [g.large])
    (mul_nonneg (mul_nonneg (pow_nonneg hD.le 5) (rowDecay_pos p g.row).le) hd)
  unfold d at *
  linarith

variable (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
  (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
  (hτ : τ ∈ stepInterval p e) (hz : ContinuousOn Z (stepInterval p e))
include h he g hτ hz

theorem CutDomain.mixed_solve (hn : keeps n j) (x : ℝ) :
    ∃ Y, Mixed p n e τ j x Z Y ∧
      ∀ Y', Mixed p n e τ j x Z Y' → EqOn Y' Y (stepInterval p e) := by
  obtain ⟨y,hy,hu⟩ := h.fixed_mixed he g hτ hz n x
  obtain ⟨Y,hw,hY⟩ := h.mixed_of_fixed he hτ g.row hn hz hy
  refine ⟨Y,hY,fun Z' hZ' => ?_⟩
  obtain ⟨w,hw'⟩ := hZ'.weighted
  have heq := hu w (hZ'.to_fixed hτ hw' (h.stepForcing_continuous he g.span n τ j hz _))
  exact (heq ▸ hw' : WeightedPath p e τ j Z' y).eq hw

theorem CutDomain.mixed_estimate (hY : Mixed p n e τ j x Z Y) (ht : t ∈ stepInterval p e) :
    let y := Real.exp (e * μ p j * (t-τ)) • Y t
    ‖y‖ ≤ 8*H*|x| ∧ ∀ i ∈ Icc (-p.h) p.h, let d := (q p j)^((i-p.h)/2)*|x|
      ‖obs p i y‖ ≤ D^6*d ∧
      ‖obs p i (y - pt 0 (y.snd j • axis j))‖ ≤ D^6 * (j:ℝ)^(-min p.h 1) * d := by
  obtain ⟨w,hw⟩ := hY.weighted
  have hf := hY.to_fixed hτ hw (h.stepForcing_continuous he g.span n τ j hz _)
  have hb (i : ℝ) (hi : i ∈ Icc (-p.h) p.h) := by
    have hu := h.fixed_bound he g hτ hz hi hf (mixMap_zero g.span n τ j Z)
    rw [sub_zero,sub_zero] at hu
    exact hu ⟨t,ht⟩
  intro y
  have heq : y = w ⟨t,ht⟩ := (hw ⟨t,ht⟩).symm
  rw [heq]
  exact ⟨g.strong_bound hτ ht (hb _ ⟨by linarith [g.order],le_rfl⟩),
    fun i hi => g.weak_bound hτ ht hi.2 (hb i hi)⟩


end FoldManifolds
