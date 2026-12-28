module
public import Solution.Curvature.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging a squared high cosine against a fixed continuous test
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem scalarMode_decay (hL : 0 < p.L) (hf : Continuous φ) :
    Tendsto (fun j => |scalarMode p φ j|) atTop (𝓝 0) := by
  have hs : Summable (fun j => scalarMode p φ j ^ 2) :=
    summable_of_sum_le (c := integralX p (fun x => φ x^2) / p.L) (fun j => sq_nonneg _)
      (fun S => (le_div_iff₀ hL).mpr (scalar_bessel hL hf.continuousOn S))
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt

theorem waveRow_decay (hL : 0 < p.L) (hf : Continuous φ) :
    Tendsto (waveRow p φ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (waveRow_le p φ) (scalarMode_decay hL hf)

theorem basis_sq_wave (p : Data) (hj : 0 < j) (s : ℝ) :
    basis p j s^2 = 1+wave p (j+j) s := by
  rw [basis_eq,mul_pow,amplitude,ite_eq_right hj.ne',Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    pow_two,wave_mul_wave,show beat j j = 0 from (beat_eq_zero _ _).mpr rfl,wave_zero,add_comm]

theorem cosine_average (hL : 0 < p.L) (hf : Continuous φ) (k : ℕ) :
    Tendsto (fun j => scalarMode p (fun s => φ s*basis p j s^2) k) atTop (𝓝 (scalarMode p φ k)) := by
  let g := fun s => φ s*basis p k s
  have hg : Continuous g := hf.mul (continuous_basis p _)
  have ht : Tendsto (fun j : ℕ => j+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id
  have hh := ((waveRow_decay hL hg).comp ht).const_add (scalarMode p φ k)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have he (s) : φ s*basis p j s^2*basis p k s = g s+g s*wave p (j+j) s := by
    rw [basis_sq_wave p hj]; unfold g; ring
  simp only [Function.comp_apply,scalarMode,waveRow,he]
  rw [integralX_add hL hg.continuousOn (hg.fun_mul (continuous_wave p _)).continuousOn,add_div]

theorem scalarMode_mul (p : Data) (φ : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    scalarMode p (fun s => c * φ s) k = c*scalarMode p φ k := by
  simp only [scalarMode,mul_assoc,integralX_const_mul,mul_div_assoc]

theorem scalarMode_bound (hL : 0 < p.L) (hf : ∀ s, |φ s| ≤ C) (k : ℕ) :
    |scalarMode p φ k| ≤ 2*C := by
  rw [scalarMode,abs_div,abs_of_pos hL,div_le_iff₀ hL,integralX,← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => φ s*basis p k s) (a := -p.L/2) (b := p.L/2)
    (C := 2*C) (fun s _ => by
      rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul (abs_basis_le _ _ _) (hf s) (abs_nonneg _) (by norm_num))
  rwa [show p.L/2- -p.L/2 = p.L by ring,abs_of_pos hL] at hi

def gapFunction (φ ψ χ : ℝ → ℝ) := (φ-ψ)-(ψ-χ)

theorem scalarMode_gap (hL : 0 < p.L) (hf : Continuous φ) (hg : Continuous ψ)
    (hh : Continuous χ) (k : ℕ) :
    scalarMode p (gapFunction φ ψ χ) k =
    secondGap (scalarMode p φ k) (scalarMode p ψ k) (scalarMode p χ k) := by
  rw [gapFunction,scalarMode_sub p hL (hf.sub hg).continuousOn (hg.sub hh).continuousOn,
    scalarMode_sub p hL hf.continuousOn hg.continuousOn,
    scalarMode_sub p hL hg.continuousOn hh.continuousOn]
  rfl

end FoldManifolds

