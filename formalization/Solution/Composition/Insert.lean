module
public import Solution.Composition.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inserting an arbitrary field in an averaged Fourier coefficient
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {g f : ℝ → ℝ} {C : ℝ} {v : X}

theorem scalarMode_basis_mul (hL : 0 < p.L) (hg : Continuous g) (j k : ℕ) :
    scalarMode p (fun s => basis p k s * g s) j =
      (amplitude k * amplitude j / 2) * (waveRow p g (k+j) + waveRow p g (beat k j)) := by
  have he (s : ℝ) : basis p k s * g s * basis p j s =
      (amplitude k * amplitude j / 2) *
        (g s * wave p (k+j) s + g s * wave p (beat k j) s) := by
    rw [basis_eq,basis_eq,← mul_add,← wave_mul_wave]
    ring
  simp only [scalarMode,he]
  rw [integralX_const_mul, integralX_add hL
    (hg.fun_mul (continuous_wave p _)).continuousOn (hg.fun_mul (continuous_wave p _)).continuousOn,
    mul_div_assoc, add_div]
  rfl

theorem scalarMode_basis_congr (hL : 0 < p.L) (hg : Continuous g) (hf : Continuous f)
    (h : ∀ j, scalarMode p g j = scalarMode p f j) (j k : ℕ) :
    scalarMode p (fun s => basis p k s * g s) j =
      scalarMode p (fun s => basis p k s * f s) j := by
  have hw (l : ℕ) : waveRow p g l = waveRow p f l := by
    apply mul_left_cancel₀ (zero_lt_one.trans_le (amplitude_bounds l).1).ne'
    simpa only [scalarMode,basis_eq,mul_left_comm (g _) (amplitude l),
      mul_left_comm (f _) (amplitude l),integralX_const_mul,waveRow,mul_div_assoc] using h l
  rw [scalarMode_basis_mul hL hg,scalarMode_basis_mul hL hf,hw,hw]

theorem scalarMode_field (hh : 1/2 < p.h) (hL : 0 < p.L) (u : X) (j : ℕ) :
    scalarMode p (field p u) j = coeff p u j := by
  rw [scalarMode,integralX,integral_field_basis p hh hL,mul_div_cancel_right₀ _ hL.ne']

theorem scalarMode_insert (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hg : Continuous g) (hC : ∀ s, |g s| ≤ C) (hv : ∀ j, coeff p v j = scalarMode p g j)
    (u : X) (j : ℕ) :
    scalarMode p (fun s => field p u s * g s) j = productCoeff p u v j := by
  have hs := hasSum_field_integral p hh hL u (hg.fun_mul (continuous_basis p j))
    (C := C * 2) (fun s => by
      rw [abs_mul]
      exact mul_le_mul (hC s) (abs_basis_le _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hC s)))
  simp only [scalarMode,integralX,mul_assoc]
  refine (hs.div_const _).unique ?_
  refine (hasSum_product_outer p hh hL u v j).congr_fun fun k => ?_
  rw [mul_div_assoc]
  have he := scalarMode_basis_congr hL (continuous_field p hh hL v) hg
    (fun l => (scalarMode_field hh hL _ l).trans (hv _)) j k
  simpa only [scalarMode,integralX,mul_assoc] using congrArg (coeff p u k * ·) he.symm

def composeX (p : Data) (F : Scalar) (e : ℝ) (x : E) := pack (mode p F e x)

theorem coeff_composeX {F : Scalar} {e : ℝ} {x : E} (h : Memℓp (mode p F e x) 2) (j : ℕ) :
    coeff p (composeX p F e x) j = scalarMode p (atField p F e x) j := by
  rw [coeff,composeX,pack_apply h,mode_scalar]

theorem FieldBox.insert {F : Scalar} {e K b : ℝ} {l : ℕ} {x : E}
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hx : FieldBox K b e x) (hf : ScalarBudget l b C F) (hl : p.h ≤ l) (u : X) (j : ℕ) :
    (q p j)^(p.h/2)*scalarMode p (fun s => field p u s * atField p F e x s) j =
      mulX p u (composeX p F e x) j := by
  rw [mulX_apply p hh hL,scalarMode_insert hh hL (hx.continuous ha hh hL hf)
    (fun s => hf.value (hx.mem ha s)) (coeff_composeX (hx.mode_bound hh hL ha hf hl le_rfl).1)]


end FoldManifolds
