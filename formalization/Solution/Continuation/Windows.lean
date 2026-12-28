module
public import Solution.Continuation.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-exponent conditions for every prefix and retained rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l j n : ℕ} {e K b C M H D R c C₀ C₁ ζ T : ℝ}

structure BandColumn (p : Data) (l : ℕ) (b C M e : ℝ) (j : ℕ) (H D : ℝ) : Prop extends
    BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D where
  full_le : 2*fullLip p l b C ≤ D
  jac_le : jacLip p l b C M ≤ D
  shift_le : shiftRemote p l b C M ≤ D
  factor_le : remoteFactor p e ≤ D
  strong_le : 8*H ≤ D
  slow_le : slowCharge p l b C M H ≤ D

theorem BandColumn.slow_time (g : BandColumn p l b C M e j H D) :
    timeSpan p e * e ≤ 3*p.b + 1 := by
  rw [timeSpan,last,sub_mul,div_mul_cancel₀ _ g.ep.ne']
  linarith [g.parameter.2,mul_le_mul_of_nonneg_right (past_bounds p g.order e).1 g.ep.le]

theorem BandColumn.span_nn (g : BandColumn p l b C M e j H D) : 0 ≤ timeSpan p e :=
  sub_nonneg.mpr g.span

theorem BandColumn.slow_nn (g : BandColumn p l b C M e j H D) (h : ForceJets p l K b C M) :
    0 ≤ slowCharge p l b C M H := by
  have := h.entry
  have := h.jacLip_nn
  have := zero_le_one.trans g.H_one
  unfold slowCharge
  positivity


theorem BandColumn.uniform_nn (g : BandColumn p l b C M e j H D)
    (h : ForceJets p l K b C M) : 0 ≤ columnUniform p l b C M H := by
  have := g.slow_nn h
  have := zero_le_one.trans g.H_one
  unfold columnUniform; positivity

theorem BandGate.pulse {L R : ℝ} (g : BandGate p e j L R H D)
    (τ : ℝ) :
    Area (past p e) (last p e) (2*D*rowDecay p j) (FoldManifolds.pulse (bandWidth p e j) τ) := by
  apply (pulse_area g.gap τ).mono
  have hd := g.pos
  rw [bandWidth,mul_inv,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left g.inv (by norm_num)) (inv_le_rowDecay _ g.row)
    (by positivity) (by positivity)


theorem ForceJets.band_columns (h : ForceJets p l K b C M)
    (hc : 0 < C₀) (hH : strongStep p l b C ≤ H) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₀ e →
      ∀ j ≥ J p e, BandColumn p l b C M e j H (bandSize C₀ e) := by
  let L := forceLip p l b C
  have h₀ : 0 < C₀/6 := by positivity
  have hu (a : ℝ) := positive_const_budget a h₀
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16),
    hu 16,hu L,hu H,positive_remote p l b C h₀,positive_gap p h₀,
    positive_over_budget (3*p.b+1) h₀,hu (2*fullLip p l b C),hu (jacLip p l b C M),
    hu (shiftRemote p l b C M),positive_remoteFactor p h₀,
    hu (8*H),hu (slowCharge p l b C M H)]
    with e he hd hl hh hr hg ht h₃ h₄ h₅ h₆ h₇ h₈ hs j hj
  have htime := step_time h.order h.lip_nonneg he (le_refl (stepExponent p L))
  refine ⟨⟨h.order,h.length,he,(J_pos p e).trans_le hj,h.entry,h.lip_nonneg,
    remoteBase_nonneg _ _ _ _ he.1,hd,hl,hr,hh,hg,htime.2.trans hH,?_,
    hs.row_budget h.order he hc.le hj⟩,h₃,h₄,h₅,h₆,h₇,h₈⟩
  refine le_trans ?_ ht
  rw [le_div_iff₀ he.1,timeSpan,last,sub_mul,div_mul_cancel₀ _ he.1.ne']
  linarith [he.2,mul_le_mul_of_nonneg_right (past_bounds p h.order e).1 he.1.le]

structure BandChain (p : Data) (l : ℕ) (b C M e H D R : ℝ) : Prop where
  parameter : e ∈ Ioc 0 p.b
  small : R ≤ 1
  column : ∀ j ≥ J p e, BandColumn p l b C M e j H D
  assembly : AssemblyGate p e (D^36) (columnUniform p l b C M H) R
  test : ∀ j ≥ J p e, ∀ n, keeps n j → DiagonalTest p n e j (D^6)
  one : ∀ n, OneStep p n e (D^6) (8*H)
  wide : ∀ n j, J p e ≤ j → keeps n j → ∀ τ ∈ stepInterval p e, ∀ Z : Path,
    ContinuousOn Z (stepInterval p e) → (∀ t ∈ stepInterval p e, fluc n (Z t)) →
    ∀ x Y, Mixed p n e τ j x Z Y → ∀ t ∈ stepInterval p e,
      let y := tilt p e τ j t • Y t
      ‖y‖ ≤ 8*H*|x| ∧ ∀ i ∈ Icc (-p.h) p.h, let d := (q p j)^((i-p.h)/2)*|x|
        ‖obs p i y‖ ≤ D^6*d ∧
        ‖obs p i (y - selectedSlow j y)‖ ≤ D^6 * rowDecay p j * d

theorem BandChain.initial (g : BandChain p l b C M e H D R) :
    BandColumn p l b C M e (J p e) H D := g.column _ le_rfl

end FoldManifolds
