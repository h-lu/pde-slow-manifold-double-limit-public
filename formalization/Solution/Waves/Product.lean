module
public import Solution.Waves.Single
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference and sum frequencies with the exact Sobolev normalizations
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

def pairWeight (p : Data) (j i m : ℕ) :=
  (q p m)^(p.h/2)*(waveWeight p j*waveWeight p i)*triple p j i m

theorem axes_product (hh : 1/2 < p.h) (hL : 0 < p.L) (j i m : ℕ) :
    mulX p (axis j) (axis i) m = pairWeight p j i m := by
  have he (s : ℝ) : field p (axis j) s * field p (axis i) s * basis p m s =
      waveWeight p j*waveWeight p i * (basis p j s * basis p i s * basis p m s) := by
    rw [field_axis,field_axis]; ring
  rw [mulX_apply p hh hL,productCoeff]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,pairWeight,triple]
  ring

theorem pairWeight_zero (hL : 0 < p.L) (hs : j+i ≠ m) (hb : beat j i ≠ m) :
    pairWeight p j i m = 0 := by
  rw [pairWeight,triple,integral_triple_zero p hL hs hb,zero_div,mul_zero]

theorem triple_difference (hL : 0 < p.L) (hj : 0 < j) (hi : 0 < i) :
    triple p j i (beat j i) = 1 / amplitude (beat j i) := by
  let m := beat j i
  have hd : j+i ≠ m := by unfold m beat; omega
  have ha : 0 < amplitude m := zero_lt_one.trans_le (amplitude_bounds m).1
  have he (s : ℝ) : basis p j s * basis p i s * basis p m s =
      wave p (j+i) s * basis p m s + wave p m s * basis p m s := by
    rw [← add_mul,show wave p (j+i) s + wave p m s = _ from (wave_mul_wave p j i s).symm,
      basis_eq p j,basis_eq p i,amplitude,amplitude,ite_eq_right hj.ne',ite_eq_right hi.ne',
      mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hf := integral_basis_mul p hL m m
  have hh : amplitude m*(∫ s in (-p.L/2)..(p.L/2), wave p m s * basis p m s) = p.L := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [← mul_assoc,← basis_eq]
    exact hf.trans (ite_eq_left rfl)
  change triple p j i m = _
  rw [triple]
  simp_rw [he]
  rw [intervalIntegral.integral_add (f := fun s => wave p (j+i) s * basis p m s)
      (g := fun s => wave p m s * basis p m s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_wave_basis_zero p hL hd,zero_add,div_eq_div_iff hL.ne' ha.ne',one_mul,mul_comm]
  exact hh

theorem pairWeight_bound (hh : 1/2 < p.h) (hL : 0 < p.L) (j i m : ℕ) :
    |pairWeight p j i m| ≤ productScale p := by
  rw [← axes_product hh hL]
  have he := mulX_bound p hh hL (axis j) (axis i)
  rw [norm_axis,norm_axis,mul_one,mul_one] at he
  exact (coord_le _ _).trans he

theorem pairWeight_pos (hL : 0 < p.L) (hj : 0 < j) (hi : 0 < i) :
    0 < pairWeight p j i (beat j i) := by
  rw [pairWeight,triple_difference hL hj hi]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (q_pos _ _) _)
    (mul_pos (waveWeight_pos _ _) (waveWeight_pos _ _))) (one_div_pos.mpr
      (zero_lt_one.trans_le (amplitude_bounds _).1))

theorem pairWeight_floor (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hi : 0 < i) (hij : i ≤ j) :
    waveWeight p j ^ 2 / 2 ≤ pairWeight p j i (beat j i) := by
  have hj := hi.trans_le hij
  have hs : waveWeight p j ≤ waveWeight p i :=
    Real.rpow_le_rpow_of_nonpos (q_pos p _) (q_mono p hij) (by linarith)
  have h₀ := waveWeight_pos p j
  have h₁ := (amplitude_bounds (beat j i)).1
  have hb : 1 ≤ (q p (beat j i))^(p.h/2) :=
    Real.one_le_rpow (by unfold q; linarith [μ_nonneg p (beat j i)]) (by linarith)
  rw [pairWeight,triple_difference hL hj hi,sq,div_eq_mul_one_div]
  refine mul_le_mul ?_ (one_div_le_one_div_of_le (zero_lt_one.trans_le h₁)
    (amplitude_bounds _).2) (by norm_num) (by have := waveWeight_pos p i; positivity)
  exact (mul_le_mul_of_nonneg_left hs h₀.le).trans
    (le_mul_of_one_le_left (mul_pos h₀ (waveWeight_pos _ _)).le hb)

end FoldManifolds

