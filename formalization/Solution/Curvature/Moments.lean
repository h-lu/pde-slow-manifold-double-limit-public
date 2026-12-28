module
public import Solution.Height.Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint tests by polynomials in the first Neumann mode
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

def peakWave (p : Data) (s : ℝ) := 1+wave p 1 s

@[fun_prop] theorem continuous_peak (p : Data) : Continuous (peakWave p) :=
  continuous_const.add (continuous_wave _ _)

theorem peak_nn (p : Data) (s : ℝ) : 0 ≤ peakWave p s := by
  unfold peakWave wave
  linarith [Real.neg_one_le_cos ((1:ℕ)*Real.pi*(s+p.L/2)/p.L)]

theorem peak_strict (hL : 0 < p.L) : StrictAntiOn (peakWave p) (spatial p) := by
  let A := fun s => (1:ℕ)*Real.pi*(s+p.L/2)/p.L
  have hp := Real.pi_pos
  have hi (s) (hs : s ∈ spatial p) : A s ∈ Icc 0 Real.pi := by
    simp only [A,Nat.cast_one,one_mul]
    refine ⟨div_nonneg (mul_nonneg hp.le (by linarith [hs.1])) hL.le,(div_le_iff₀ hL).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hp.le
  intro s hs t ht hst
  exact add_lt_add_right (Real.strictAntiOn_cos (hi _ hs) (hi _ ht)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (add_lt_add_left hst _) (by positivity)) hL)) _

theorem vanishing_moments (hL : 0 < p.L) (hf : Continuous φ)
    (hz : ∀ k, scalarMode p φ k = 0) (n : ℕ) (k : ℕ) :
    integralX p (fun s => φ s*(peakWave p s)^n * wave p k s) = 0 := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero,mul_one]
    have hh := waveRow_le p φ k
    rw [hz,abs_zero,abs_nonpos_iff,waveRow,div_eq_zero_iff] at hh
    exact hh.resolve_right hL.ne'
  | succ n ih =>
    let f := fun k s => φ s*(peakWave p s)^n*wave p k s
    have hc (k) : ContinuousOn (f k) (spatial p) :=
      ((hf.mul ((continuous_peak p).pow _)).mul (continuous_wave _ _)).continuousOn
    have he (s) : φ s*peakWave p s^(n+1)*wave p k s =
        f k s + (1/2)*(f (1+k) s+f (beat 1 k) s) := by
      unfold f
      rw [← mul_add,← wave_mul_wave,pow_succ]
      unfold peakWave
      ring
    simp only [he]
    rw [integralX_add hL (hc k) (((hc _).fun_add (hc _)).const_mul _),
      integralX_const_mul,integralX_add hL (hc _) (hc _)]
    unfold f
    rw [ih,ih,ih]
    ring

theorem peak_power_lower (hL : 0 < p.L) (hs : s ∈ Ioc (-p.L/2) (p.L/2)) (n : ℕ) :
    (s- -p.L/2)*peakWave p s^n ≤ integralX p (fun x => peakWave p x^n) := by
  have hc := (continuous_peak p).pow n
  have hi := intervalIntegral.integral_mono_on hs.1.le
    (intervalIntegrable_const (c := peakWave p s^n) (μ := volume))
    (hc.intervalIntegrable _ _) (fun x hx =>
      pow_le_pow_left₀ (peak_nn p s) ((peak_strict hL).antitoneOn
        (Icc_subset_Icc_right hs.2 hx) ⟨hs.1.le,hs.2⟩ hx.2) n)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans (intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2
    (Eventually.of_forall (fun x => pow_nonneg (peak_nn p x) n)) (hc.intervalIntegrable _ _))

end FoldManifolds
