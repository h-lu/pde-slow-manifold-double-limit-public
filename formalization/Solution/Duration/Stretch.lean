module
public import Solution.Duration.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time rescaling and its differential on a strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M R L t r δ d H c a u s T : ℝ}
  {S : Family} {y z v w : W} {x x' h : D} {V : Set D} {A B : Col}

def stretch (a b : ℝ) (x : D) := par (a*x.fst+b) x.snd
def stretchCost (d H C : ℝ) := max (H+C+1) ((1+C)/d+1)

theorem stretch_bounds (hd : 0 < d) (ha : a ∈ Icc d H) (hc : 0 ≤ C)
    (hb : |b| ≤ C*‖x.snd‖) :
    ‖x‖ ≤ stretchCost d H C*‖stretch a b x‖ ∧ ‖stretch a b x‖ ≤ stretchCost d H C*‖x‖ := by
  have hs := WithLp.norm_snd_le _ x
  have ht : |x.fst| ≤ ‖x‖ := WithLp.norm_fst_le _ x
  have ha' := hd.trans_le ha.1
  have hH := ha'.trans_le ha.2
  have h₁ : |a*x.fst + b| ≤ ‖stretch a b x‖ := WithLp.norm_fst_le _ (stretch a b x)
  have h₂ : ‖x.snd‖ ≤ ‖stretch a b x‖ := WithLp.norm_snd_le _ (stretch a b x)
  constructor
  · have hi : |x.fst| ≤ (1+C)/d*‖stretch a b x‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
      calc
        _ ≤ a * |x.fst| := mul_le_mul_of_nonneg_right ha.1 (abs_nonneg _)
        _ = |a*x.fst+b-b| := by rw [add_sub_cancel_right,abs_mul,abs_of_pos ha']
        _ ≤ _ := (abs_sub _ _).trans (by
          rw [add_mul,one_mul]
          exact add_le_add h₁ (hb.trans (mul_le_mul_of_nonneg_left h₂ hc)))
    refine (norm_par_le x.fst x.snd).trans ?_
    refine (add_le_add hi h₂).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · refine (norm_par_le _ _).trans ?_
    have hu : |a*x.fst| ≤ H*‖x‖ := by
      rw [abs_mul,abs_of_pos ha']
      exact mul_le_mul ha.2 ht (abs_nonneg _) hH.le
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add hu
      (hb.trans (mul_le_mul_of_nonneg_left hs hc)))) hs).trans ?_
    rw [← add_mul,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

def rescaleTime (f : W → ℝ) (x : D) := par (x.fst*f x.snd) x.snd

theorem rescale_sub (f : W → ℝ) (x y : D) : rescaleTime f x - rescaleTime f y =
    stretch (f x.snd) (y.fst*(f x.snd-f y.snd)) (x-y) := by
  apply par_ext
  · simp [rescaleTime,stretch]; ring
  · rfl

theorem rescale_smooth {f : W → ℝ} (hf : ContDiffAt ℝ 1 f x.snd) :
    ContDiffAt ℝ 1 (rescaleTime f) x := by
  have he : rescaleTime f = fun y => parTime (timeCL y * f (labelCL y)) + parLabel (labelCL y) := by
    ext1 y
    simp only [parTime_apply,parLabel_apply,par_add,add_zero,zero_add]
    rfl
  rw [he]
  exact (parTime.contDiff.contDiffAt.comp x (timeCL.contDiff.contDiffAt.mul
    (hf.comp x labelCL.contDiff.contDiffAt))).add
    (parLabel.contDiff.contDiffAt.comp x labelCL.contDiff.contDiffAt)

theorem rescale_derivative {f : W → ℝ} (hf : ContDiffAt ℝ 1 f x.snd) (v : D) :
    fderiv ℝ (rescaleTime f) x v =
      stretch (f x.snd) (x.fst * fderiv ℝ f x.snd v.snd) v := by
  have hd := timeCL.hasFDerivAt.mul (((hf.differentiableAt one_ne_zero).hasFDerivAt).comp
    x labelCL.hasFDerivAt)
  have hh := (parTime.hasFDerivAt.comp x hd).add (parLabel ∘L labelCL).hasFDerivAt
  have he := hh.congr_of_eventuallyEq (f₁ := rescaleTime f) (by
    filter_upwards with y
    change par _ _ = par (y.fst*f y.snd) 0 + par 0 y.snd
    rw [par_add,add_zero,zero_add])
  rw [he.fderiv]
  change par (x.fst * fderiv ℝ f x.snd v.snd + f x.snd*v.fst) 0 + par 0 v.snd = _
  rw [stretch,par_add,add_zero,zero_add,add_comm]


end FoldManifolds
