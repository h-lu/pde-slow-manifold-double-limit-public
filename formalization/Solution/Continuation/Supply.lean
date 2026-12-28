module
public import Solution.Continuation.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform chain of bands from finite costs without increasing the rank exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l j n : ℕ} {e K b C M H D R c C₀ C₁ ζ T : ℝ}

def bandUniform (p : Data) (l : ℕ) (b C T : ℝ) :=
  max (strongStep p l b C) (4*strongStep p l b C*T)

def bandReserve (p : Data) (l : ℕ) (b C : ℝ) := max 2 (4*strongStep p l b C)

theorem ForceJets.band_chain (h : ForceJets p l K b C M)
    (hc : 0 < C₀) (hc' : C₀ < C₁) (hζ : 0 < ζ) (hB : 1 ≤ p.B)
    (hT : 0 < T) (hR : R ≤ 1)
    (hR' : 4*columnUniform p l b C M (bandUniform p l b C T)*R ≤ 1/4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Separated p C₁ e →
      bandReserve p l b C * Real.exp (C₀/e) ≤ Real.exp (C₁/e) →
      (∀ n, 0 < n → RowCost p n e (Real.exp (C₀/e)) ζ ∧ StepCost p n e (Real.exp (C₀/e)) T) →
      BandChain p l b C M e (bandUniform p l b C T) (bandSize C₁ e) R := by
  let H := bandUniform p l b C T
  have hH : strongStep p l b C ≤ H := le_max_left _ _
  have hc₁ := hc.trans hc'
  filter_upwards [h.band_columns hc₁ hH,positive_const_budget (12*rowSumCost p)
      (by positivity : 0 < C₁/6),eventual_row_band (forceLip p l b C) hζ hB,
      Ioc_mem_nhdsGT h.entry] with e hg hd hz he hs hb hu
  let E₀ := Real.exp (C₀/e)
  let D := bandSize C₁ e
  have h₂ : D^6 = Real.exp (C₁/e) := bandSize_pow _ _
  have hp : 0 < E₀ := Real.exp_pos _
  have hE : 1 ≤ E₀ := Real.one_le_exp_iff.mpr (div_nonneg hc.le he.1.le)
  have h₃ : E₀ ≤ D^6 :=
    (le_mul_of_one_le_left hp.le (show 1 ≤ bandReserve p l b C from
      le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _))).trans (hb.trans_eq h₂.symm)
  have h₄ : 4*strongStep p l b C*E₀ ≤ D^6 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le).trans (hb.trans_eq h₂.symm)
  have h₅ : 4*strongStep p l b C*T ≤ 8*H :=
    (le_max_right _ _).trans (le_mul_of_one_le_left
      ((Real.exp_pos _).le.trans hH) (by norm_num))
  have gc := hg hs
  have g := gc _ le_rfl
  have ht (j) (hj : J p e ≤ j) n (hn : keeps n j) : DiagonalTest p n e j E₀ :=
    (h.row_test he (fun n h => (hu n h).1) n).all_rows hE h he g.parameter.2 hj hn (hz j hj)
  have ht' (j) (hj : J p e ≤ j) n (hn : keeps n j) : DiagonalTest p n e j (D^6) :=
    fun k hk Y hy hf => (ht j hj n hn _ hk Y hy hf).mono h₃
  have ho (n) : OneStep p n e E₀ T :=
    h.one_step_of_costs he (fun j hj => (gc j hj).toBandGate) ht'
      (fun n h => (hu n h).2) n
  have hw (n) := h.wide_step_bounds he (ho n) hT.le (fun _ hj => (gc _ hj).toBandGate)
    hp.le h₃ hH h₄ h₅
  exact ⟨he,hR,gc,⟨h.order,h.length,he.1,by positivity,g.uniform_nn h,
    band_assembly hs hc₁.le g.parameter hd,hR'⟩,ht',
    fun n => (hw n).one_step h he gc (fun j hj => ht' j hj n),hw⟩

end FoldManifolds
