module
public import Solution.Composition.Orthogonal
public import Solution.Dynamics.Heat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sine companion and integration by parts for the Neumann basis
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable (p : Data)

def frequency (j : ℕ) := (j:ℝ)*Real.pi / p.L
def phase (j : ℕ) (s : ℝ) := (j:ℝ)*Real.pi*(s+p.L/2)/p.L
def sine (j : ℕ) (s : ℝ) := amplitude j * Real.sin (phase p j s)

@[simp] theorem frequency_zero : frequency p 0 = 0 := by simp [frequency]
@[simp] theorem sine_zero (s : ℝ) : sine p 0 s = 0 := by simp [sine,phase]

theorem phase_deriv (j : ℕ) (s : ℝ) : HasDerivAt (phase p j) (frequency p j) s := by
  simpa [frequency] using!
    ((((hasDerivAt_id' s).add_const (p.L/2)).const_mul ((j:ℝ)*Real.pi)).div_const p.L)

theorem sine_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (sine p j) (frequency p j*basis p j s) s := by
  rw [basis_eq]
  convert (phase_deriv p j s).sin.const_mul (amplitude j) using 1
  · rfl
  change _ = amplitude j * (wave p j s * frequency p j)
  ring

theorem basis_deriv (j : ℕ) (s : ℝ) :
    HasDerivAt (basis p j) (-frequency p j*sine p j s) s := by
  rw [show basis p j = _ from funext (basis_eq p j)]
  convert (phase_deriv p j s).cos.const_mul (amplitude j) using 1
  · rfl
  rw [sine]
  ring

@[fun_prop] theorem continuous_sine (j : ℕ) : Continuous (sine p j) :=
  continuous_iff_continuousAt.mpr fun s => (sine_deriv p j s).continuousAt

theorem sine_at_ends (hL : 0 < p.L) (j : ℕ) :
    sine p j (-p.L/2) = 0 ∧ sine p j (p.L/2) = 0 := by
  have he : phase p j (p.L/2) = (j:ℝ)*Real.pi := by unfold phase; field_simp; ring
  constructor
  · simp [sine,phase,neg_div]
  · simp [sine,he,Real.sin_nat_mul_pi]

theorem sine_product (j k : ℕ) (s : ℝ) :
    sine p j s * sine p k s = basis p j s * basis p k s -
      (amplitude j*amplitude k)*wave p (j+k) s := by
  have he : wave p (j+k) s = Real.cos (phase p j s + phase p k s) := by
    unfold phase wave
    rw [Nat.cast_add,add_mul,add_mul,add_div]
  rw [basis_eq,basis_eq,he,Real.cos_add,sine,sine]
  change _ = (amplitude j*Real.cos (phase p j s)) * (amplitude k*Real.cos (phase p k s)) - _
  ring

theorem sine_rows (hL : 0 < p.L) (S : Finset ℕ) : OrthogonalRows p (sine p) (S.erase 0) := by
  refine ⟨fun j _ => continuous_sine p j,?_⟩
  intro j hj k _
  have hne : j+k ≠ 0 := by have := (Finset.mem_erase.mp hj).1; omega
  simp_rw [sine_product]
  have hc := ((continuous_basis p j).fun_mul (continuous_basis p k)).continuousOn (s := spatial p)
  rw [integralX_sub p hL hc ((continuous_wave p (j+k)).continuousOn.const_mul _),
    integralX_const_mul,integralX,integralX,integral_wave p hL,ite_eq_right hne,
    mul_zero,sub_zero]
  exact integral_basis_mul p hL _ _

variable {f f' : ℝ → ℝ}

theorem hasDerivAt_coefficient (hL : 0 < p.L) (hf : ContinuousOn f (spatial p))
    (hf' : ContinuousOn f' (spatial p)) (hd : ∀ s ∈ spatial p, HasDerivAt f (f' s) s)
    (j : ℕ) :
    analysisRow p (sine p) f' j = -frequency p j * scalarMode p f j := by
  have ha : ∀ s ∈ uIcc (-p.L/2) (p.L/2),
      HasDerivAt (fun r => f r * sine p j r)
        (f' s * sine p j s + frequency p j * (f s * basis p j s)) s := by
    rw [uIcc_of_le (spatial_le p hL)]
    intro s hs
    convert (hd s hs).fun_mul (sine_deriv p j s) using 1
    ring
  have hx := hf'.fun_mul (continuous_sine p j).continuousOn
  have hy := (hf.fun_mul (continuous_basis p j).continuousOn).const_mul (frequency p j)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun s => f' s * sine p j s + frequency p j * (f s * basis p j s)) ha
    ((hx.add hy).intervalIntegrable_of_Icc (spatial_le p hL))
  rw [(sine_at_ends p hL j).1,(sine_at_ends p hL j).2,mul_zero,mul_zero,
    sub_zero,intervalIntegral.integral_add (hx.intervalIntegrable_of_Icc (spatial_le p hL))
      (hy.intervalIntegrable_of_Icc (spatial_le p hL)),intervalIntegral.integral_const_mul] at ht
  rw [analysisRow,scalarMode,integralX,integralX,eq_neg_of_add_eq_zero_left ht]
  ring

theorem derivative_bessel (hL : 0 < p.L) (hf : ContinuousOn f (spatial p))
    (hf' : ContinuousOn f' (spatial p)) (hd : ∀ s ∈ spatial p, HasDerivAt f (f' s) s)
    (S : Finset ℕ) :
    (∑ j ∈ S, μ p j * scalarMode p f j ^ 2)*p.L ≤ integralX p (fun s => f' s ^ 2) := by
  have h := (sine_rows p hL S).bessel hL hf'
  simp_rw [hasDerivAt_coefficient p hL hf hf' hd,mul_pow,neg_sq] at h
  have he : ∑ j ∈ S.erase 0, frequency p j ^ 2 * scalarMode p f j ^ 2 =
      ∑ j ∈ S, frequency p j ^ 2 * scalarMode p f j ^ 2 :=
    Finset.sum_subset (Finset.erase_subset _ _) fun j hj hj' => by
      have hj₀ : j = 0 := by simpa [hj] using hj'
      simp [hj₀]
  rw [he] at h
  exact h


end FoldManifolds
