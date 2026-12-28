module
public import Solution.Pairs.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation of the scalar Hessian on two varying slopes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

variable {P₀ P₁ : BoxPoint}

def waveForm (f : Scalar) (x : BoxPoint) (a b : ℝ) := hessianValue f x a 1 b 1

theorem waveForm_eq (hf : ContDiffAt ℝ ∞ f₀ P₀) (a b : ℝ) :
    waveForm f₀ P₀ a b =
      second f₀ P₀ eU eU*a*b + second f₀ P₀ eU eV*(a+b) + second f₀ P₀ eV eV := by
  rw [waveForm,hessian_expand hf,mul_one,one_mul,mul_one,mul_one]

theorem hessian_homogeneous (hf : ContDiffAt ℝ ∞ f₀ P₀) (a b c d : ℝ) :
    hessianValue f₀ P₀ (a*b) b (c*d) d = waveForm f₀ P₀ a c * (b*d) := by
  rw [waveForm_eq hf,hessian_expand hf]; ring

theorem ScalarBudget.second_entry (h : ScalarBudget (l+4) b C f₀)
    (hx : P₀ ∈ closedBall 0 b) (hu : ‖v₀‖ = 1) (hv : ‖v₁‖ = 1) :
    |second f₀ P₀ v₀ v₁| ≤ C := by
  rw [← second_partial (h.2 _ hx).1]
  exact ((h.partial hv).partial hu).value hx

theorem ScalarBudget.second_change (h : ScalarBudget (l+4) b C f₀)
    (hx : P₀ ∈ closedBall 0 b) (hy : P₁ ∈ closedBall 0 b)
    (hu : ‖v₀‖ = 1) (hv : ‖v₁‖ = 1) :
    |second f₀ P₀ v₀ v₁-second f₀ P₁ v₀ v₁| ≤ C*‖P₀-P₁‖ := by
  rw [← second_partial (h.2 _ hx).1,← second_partial (h.2 _ hy).1]
  exact ((h.partial hv).partial hu).lipschitz (by omega) hx hy

theorem ScalarBudget.form_change (h : ScalarBudget (l+4) b C f₀)
    (hx : P₀ ∈ closedBall 0 b) (ha : |a| ≤ R) (c d : ℝ) :
    |waveForm f₀ P₀ c a-waveForm f₀ P₀ d a| ≤ C*(R+1)*|c-d| := by
  have hf := (h.2 _ hx).1
  rw [waveForm_eq hf,waveForm_eq hf,show
    second f₀ P₀ eU eU*c*a + second f₀ P₀ eU eV*(c+a) + second f₀ P₀ eV eV -
    (second f₀ P₀ eU eU*d*a + second f₀ P₀ eU eV*(d+a) + second f₀ P₀ eV eV) =
    (second f₀ P₀ eU eU*a+second f₀ P₀ eU eV)*(c-d) by ring,abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,mul_add,mul_one]
  exact add_le_add (mul_le_mul (h.second_entry hx norm_eU norm_eU) ha (abs_nonneg _) h.1)
    (h.second_entry hx norm_eU norm_eV)

theorem ScalarBudget.form_base (h : ScalarBudget (l+4) b C f₀)
    (hx : P₀ ∈ closedBall 0 b) (ha : |a| ≤ R) (c : ℝ) :
    |waveForm f₀ P₀ c a-second f₀ P₀ eV eV| ≤ C*(R+1)*|c| + C*|a| := by
  have hu := h.form_change hx ha c 0
  rw [sub_zero] at hu
  refine (abs_sub_le _ (waveForm f₀ P₀ 0 a) _).trans (add_le_add hu ?_)
  rw [waveForm_eq (h.2 _ hx).1,mul_zero,zero_mul,zero_add,zero_add,add_sub_cancel_right,abs_mul]
  exact mul_le_mul_of_nonneg_right (h.second_entry hx norm_eU norm_eV) (abs_nonneg _)

theorem WaveWindow.point_motion (g : WaveWindow p l K b C M e τ T A)
    (ht : t ∈ Icc τ T) :
    ‖rowPoint p A e t-rowPoint p A e τ‖ ≤ (C+1)*(t-τ) := by
  have hs := sub_nonneg.mpr ht.1
  have ha := g.motion ht (left_mem_Icc.mpr g.endTime.1)
  rw [abs_of_nonneg hs] at ha
  change ‖(A t-A τ,clock p e t-clock p e τ,e-e)‖ ≤ _
  rw [box_norm,sub_self,abs_zero,show clock p e t-clock p e τ = -(e*(t-τ)) by unfold clock; ring,
    abs_neg,abs_mul,abs_of_pos g.small.1,abs_of_nonneg hs,add_mul,one_mul]
  have hz := mul_nonneg g.cap.positive.le hs
  exact ⟨by linarith,(mul_le_of_le_one_left hs g.one).trans (le_add_of_nonneg_left hz),add_nonneg hz hs⟩

theorem WaveLaunch.source_eq (g : WaveLaunch p n l K b C M e τ T δ A k)
    (hf : ScalarBudget (l+4) b D₀ f₀) (hi : 0 < i) (hj : 0 < j) (hk : keeps n i)
    (hk' : keeps n j) (ht : t ∈ Icc τ T) :
    waveSource p n e τ A k i j f₀ t =
      waveForm f₀ (rowPoint p A e t) (waveRatio p n e τ A k i t) (waveRatio p n e τ A k j t) *
        (waveSlow p n e τ A k i t*waveSlow p n e τ A k j t) := by
  rw [waveSource,g.ratio_row hi hk ht,g.ratio_row hj hk' ht,
    hessian_homogeneous (hf.2 _ (g.in_box ht)).1]

end FoldManifolds

