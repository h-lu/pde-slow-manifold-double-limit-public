module
public import Solution.Mixed.Gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform decay of transmission from the prescribed slow coordinate to the exceptional row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def rowDecay (p : Data) (j : ℕ) := (j:ℝ)^(-min p.h 1)

def remoteBase (p : Data) (l : ℕ) (b C e : ℝ) :=
  2 * ((48 * (4:ℝ)^(p.h/2) * (μ p 1*e/2)^(-p.h/2)) * compositionBound p b C l) *
    cutConstant p.χ

variable {p : Data} {e b C i : ℝ} {l j k : ℕ}

theorem rowDecay_pos (p : Data) (hj : 0 < j) : 0 < rowDecay p j :=
  Real.rpow_pos_of_pos (by positivity) _

theorem inv_le_rowDecay (p : Data) (hj : 0 < j) : (j:ℝ)⁻¹ ≤ rowDecay p j := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hj' (neg_le_neg (min_le_right _ _))

theorem remoteBase_nonneg (p : Data) (l : ℕ) (b C : ℝ) {e : ℝ} (he : 0 < e) :
    0 ≤ remoteBase p l b C e := by
  have := μ_nonneg p 1
  have := cutConstant_nonneg p.χ
  unfold remoteBase compositionBound
  positivity

theorem CloseFast.q_decay (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j)
    (h : CloseFast p e j k) :
    (q p k)^(-p.h/2) ≤ (μ p 1*e/2)^(-p.h/2) * rowDecay p j := by
  have hμ := μ_pos p hL (show 0 < 1 by decide)
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hb : μ p 1*e/2*(j:ℝ)^2 ≤ q p k := by
    rw [q,μ_eq_mul_sq p k]
    linarith [mul_le_mul_of_nonneg_right (h.squares hL he hj).1.le hμ.le]
  have ht := Real.rpow_le_rpow_of_nonpos (by positivity) hb
    (show -p.h/2 ≤ 0 by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (2:ℕ)*(-p.h/2) = -p.h by push_cast; ring] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hj' (neg_le_neg (min_le_left _ _))) (by positivity))

theorem CloseFast.decay (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j)
    (h : CloseFast p e j k) (l : ℕ) (b C : ℝ) :
    remoteCut p l b C k ≤ remoteBase p l b C e * rowDecay p j := by
  have h₁ := cutConstant_nonneg p.χ
  have h₂ : 0 ≤ compositionBound p b C l := Real.sqrt_nonneg _
  unfold remoteCut remoteLip remoteScale remoteBase
  refine le_trans ?_ (le_of_eq (show
    2 * ((48 * (4:ℝ)^(p.h/2) * ((μ p 1*e/2)^(-p.h/2) * rowDecay p j)) *
      compositionBound p b C l) * cutConstant p.χ = _ by ring))
  gcongr
  exact h.q_decay hh hL he hj


end FoldManifolds

