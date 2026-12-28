module
public import Solution.Spectral.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bessel's inequality and the physical order-zero norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable (p : Data)

def spatial := Icc (-p.L/2) (p.L/2)
def integralX (g : ℝ → ℝ) := ∫ s in (-p.L/2)..(p.L/2), g s
def scalarMode (g : ℝ → ℝ) (j : ℕ) := integralX p (fun s => g s * basis p j s) / p.L

theorem lower_zero_apply (hh : 0 ≤ p.h) (u : X) (j : ℕ) :
    lower p 0 u j = coeff p u j := by simp [lower_coord p hh,coeff]

theorem coeff_sub (u v : X) (j : ℕ) :
    coeff p (u-v) j = coeff p u j - coeff p v j := by simp [coeff,mul_sub]

theorem coeff_smul (c : ℝ) (u : X) (j : ℕ) :
    coeff p (c • u) j = c * coeff p u j := by simp [coeff]; ring

theorem mode_scalar (F : Scalar) (e : ℝ) (y : E) (j : ℕ) :
    (q p j)^(-p.h/2) * mode p F e y j = scalarMode p (atField p F e y) j := by
  rw [mode,← mul_assoc,← Real.rpow_add (q_pos p j),neg_div,neg_add_cancel,Real.rpow_zero,one_mul]
  rfl

theorem spatial_le (hL : 0 < p.L) : -p.L/2 ≤ p.L/2 := by linarith

theorem integralX_sub {g f : ℝ → ℝ} (hL : 0 < p.L) (hg : ContinuousOn g (spatial p))
    (hf : ContinuousOn f (spatial p)) :
    integralX p (fun s => g s - f s) = integralX p g - integralX p f :=
  intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc (spatial_le p hL))
    (hf.intervalIntegrable_of_Icc (spatial_le p hL))

theorem integralX_const_mul (c : ℝ) (g : ℝ → ℝ) :
    integralX p (fun s => c * g s) = c * integralX p g :=
  intervalIntegral.integral_const_mul _ _

theorem scalarMode_sub {g f : ℝ → ℝ} (hL : 0 < p.L) (hg : ContinuousOn g (spatial p))
    (hf : ContinuousOn f (spatial p)) (j : ℕ) :
    scalarMode p (g-f) j = scalarMode p g j - scalarMode p f j := by
  simp only [scalarMode,Pi.sub_apply,sub_mul]
  have hc := (continuous_basis p j).continuousOn (s := spatial p)
  rw [integralX_sub p hL (g := fun s => g s * basis p j s) (f := fun s => f s * basis p j s)
    (hg.mul hc) (hf.mul hc),sub_div]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem integralX_sq (u : X) :
    integralX p (fun s => field p u s ^ 2) = ‖lower p 0 u‖^2*p.L := by
  have hs := average_sq p hh hL u
  rw [mulX_apply p hh hL, q_zero, Real.one_rpow, one_mul] at hs
  simp only [productCoeff,basis_zero,mul_one] at hs
  simp only [integralX, sq (field p u _)]
  exact (div_eq_iff hL.ne').mp hs

omit hh in
theorem integralX_partial {n : ℕ} (hn : 0 < n) (u : X) {g : ℝ → ℝ}
    (hg : ContinuousOn g (spatial p)) :
    integralX p (fun s => field p (P n u) s * g s) =
      (∑ j ∈ Finset.range n, coeff p u j * scalarMode p g j) * p.L := by
  have hb (j : ℕ) := ((continuous_const (y := coeff p u j)).mul (continuous_basis p j)).continuousOn
    (s := spatial p)
  simp only [integralX, field_P p u hn, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j s => coeff p u j * basis p j s * g s)
    (fun j _ => ((hb j).mul hg).intervalIntegrable_of_Icc (spatial_le p hL))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scalarMode,mul_assoc (coeff p u j),div_mul_cancel₀ _ hL.ne']
  simp only [mul_assoc,intervalIntegral.integral_const_mul,integralX,mul_comm (basis p j _)]

theorem bessel_field {g : ℝ → ℝ} (hg : ContinuousOn g (spatial p))
    {u : X} (hu : ∀ j, coeff p u j = scalarMode p g j) :
    ‖lower p 0 u‖^2*p.L ≤ integralX p (fun s => g s ^ 2) := by
  have ht : Tendsto (fun n => integralX p (fun s => field p (P n u) s * g s))
      atTop (𝓝 (‖lower p 0 u‖^2*p.L)) := by
    apply ((hasSum_sq (lower p 0 u)).tendsto_sum_nat.mul_const p.L).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [integralX_partial p hL hn u hg]
    simp only [lower_zero_apply p (show 0 ≤ p.h by linarith),hu,sq]
  have ht' : Tendsto (fun n => ‖lower p 0 (P n u)‖^2*p.L)
      atTop (𝓝 (‖lower p 0 u‖^2*p.L)) :=
    ((((lower_lipschitz p (show 0 ≤ p.h by linarith)).continuous.tendsto u).comp
      (P_tendsto u)).norm.pow 2).mul_const p.L
  have he := (ht.const_mul 2).sub ht'
  rw [show 2 * (‖lower p 0 u‖^2*p.L) - ‖lower p 0 u‖^2*p.L = ‖lower p 0 u‖^2*p.L by ring] at he
  apply le_of_tendsto he
  refine Eventually.of_forall fun n => ?_
  let v := field p (P n u)
  have hv : ContinuousOn v (spatial p) := (continuous_field p hh hL _).continuousOn
  have hab := spatial_le p hL
  change 2 * integralX p (fun s => v s * g s) - ‖lower p 0 (P n u)‖^2*p.L ≤ _
  rw [← integralX_sq p hh hL,← integralX_const_mul,
    ← integralX_sub p hL (g := fun s => 2*(v s * g s)) (f := fun s => v s ^ 2)
      (continuousOn_const.mul (hv.mul hg)) (hv.pow 2)]
  exact intervalIntegral.integral_mono_on hab
    ((((continuousOn_const (c := (2:ℝ))).mul (hv.mul hg)).sub (hv.pow 2)).intervalIntegrable_of_Icc hab)
    ((hg.pow 2).intervalIntegrable_of_Icc hab)
    (fun s _ => by nlinarith [sq_nonneg (g s - v s)])


end FoldManifolds
