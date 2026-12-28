module
public import Solution.Starter.Regularity
public import Solution.Starter.Extension
public import Solution.Mixed.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One exponential budget for all starting labels and ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {D₀ R E₀ C₀ : ℝ}

structure StartGate (p : Data) (l : ℕ) (b C δ e R E₀ : ℝ) : Prop where
  parameter : e ∈ Ioc 0 p.b
  small : e ≤ 1
  large : 8 ≤ R
  duration : stepLength p e ≤ R
  flow : flowCost p l b C e ≤ R
  seed : δ/2 + p.d ≤ R
  lip : rootLip p+1 ≤ R
  force : forceBound p l b C ≤ R
  time : timeLip p l b C ≤ R
  spectrum : μ p 1 ≤ R
  inverse : inverseScale p ≤ R
  rank : forceBound p l b C/e ≤ R
  cap : R^6 ≤ E₀

theorem StartGate.resize (g : StartGate p l b C δ e R E₀) (r : ℝ) :
    StartGate {p with r := r} l b C δ e R E₀ := by
  let a := {p with r := r}
  have hc : compositionBound a b C l = compositionBound p b C l := by
    unfold compositionBound
    rw [compCost_congr (show a.L = p.L from rfl)]
  have hl : compositionLip a b C l = compositionLip p b C l := by
    unfold compositionLip
    rw [hc]; rfl
  have hf : forceBound a l b C = forceBound p l b C := by rw [forceBound,hc]; rfl
  change StartGate a l b C δ e R E₀
  refine ⟨g.parameter,g.small,g.large,g.duration,?_,g.seed,g.lip,hf.trans_le g.force,?_,
    g.spectrum,g.inverse,by rw [hf]; exact g.rank,g.cap⟩
  · unfold flowCost forceLip cutLip
    rw [hl]
    exact g.flow
  · unfold timeLip fullLip
    rw [hl]
    exact g.time

theorem CutDomain.start_gate (h : CutDomain p l K b C) (hc : mixedExponent p l b C ≤ C₀) (δ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), StartGate p l b C δ e (Real.exp ((C₀/6)/e)) (Real.exp (C₀/e)) := by
  have hc₁ : stepExponent p (forceLip p l b C) ≤ C₀/6 := by linarith [(max_le_iff.mp hc).2]
  have hc₂ := (stepExponent_one h.entry h.lip_nonneg).trans hc₁
  have ht (a : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), a ≤ Real.exp ((C₀/6)/e) := by
    simpa only [neg_zero,Real.rpow_zero,mul_one] using absorb_inverse_power a 0 hc₂
  filter_upwards [Ioc_mem_nhdsGT h.entry,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16),
    ht 8,absorb_inverse_power (3*p.b+1) 1 hc₂,ht (δ/2+p.d),ht (rootLip p+1),
    ht (forceBound p l b C),ht (timeLip p l b C),ht (μ p 1),ht (inverseScale p),
    absorb_inverse_power (forceBound p l b C) 1 hc₂]
    with e he he' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [Real.rpow_neg_one,← div_eq_mul_inv] at h₂ h₉
  refine ⟨he,by linarith [he'.2],h₁,?_,?_,h₃,h₄,h₅,h₆,h₇,h₈,h₉,?_⟩
  · refine le_trans ?_ h₂
    rw [le_div_iff₀ he.1,stepLength,last,sub_mul,div_mul_cancel₀ _ he.1.ne']
    linarith [he'.2,mul_le_mul_of_nonneg_right (past_bounds p h.order e).1 he.1.le]
  · have hd : 0 ≤ stepLength p e := sub_nonneg.mpr ((past_bounds p h.order e).2.le.trans
      (div_nonneg (mul_nonneg (by norm_num) h.entry.le) he.1.le))
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show forceLip p l b C ≤ stepRate (forceLip p l b C) by unfold stepRate; linarith [h.lip_nonneg])
      hd)).trans (step_time h.order h.lip_nonneg he' hc₁).1
  · rw [← Real.exp_nat_mul]
    exact le_of_eq (by congr 1; push_cast; ring)


end FoldManifolds
