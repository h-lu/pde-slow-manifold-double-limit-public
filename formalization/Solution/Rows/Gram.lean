module
public import Solution.Rows.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square summation from diagonal and cross inner product bounds
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {v : ℕ → B}

structure GramBound (m n : ℕ) (D : ℝ) (v : ℕ → B) : Prop where
  pos : 0 ≤ D
  norm : ∀ j ∈ Ico m n, ‖v j‖ ≤ D/j
  cross : ∀ j ∈ Ico m n, ∀ k ∈ Ico (j+1) n, inner ℝ (v j) (v k) ≤ D^2*crossWeight j k

theorem GramBound.mono (h : GramBound m n D v) (hj : m ≤ j) : GramBound j n D v :=
  ⟨h.pos,fun _ hi => h.norm _ (Ico_subset_Ico_left hj hi),
    fun _ hi => h.cross _ (Ico_subset_Ico_left hj hi)⟩

theorem GramBound.squared {m : ℕ} (h : GramBound m n D v) (hm : 0 < m) :
    ‖∑ j ∈ Finset.Ico m n, v j‖^2 ≤ D^2 * logTail m := by
  by_cases hn : m < n
  · have hi : inner ℝ (v m) (∑ j ∈ Finset.Ico (m+1) n, v j) ≤
        D^2 * ((harmonic m:ℝ)/(m:ℝ)^2) := by
      rw [inner_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (crossWeight_sum hm hn) (sq_nonneg D))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        h.cross m ⟨le_rfl,hn⟩ j (Finset.mem_Ico.mp hj)
    have hd := pow_le_pow_left₀ (norm_nonneg _) (h.norm m ⟨le_rfl,hn⟩) 2
    rw [div_pow] at hd
    have hs := (h.mono (Nat.le_succ m)).squared (Nat.succ_pos _)
    rw [Finset.sum_eq_sum_Ico_succ_bot hn,norm_add_sq_real]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (logTail_difference hm) (sq_nonneg D))
    rw [Nat.succ_eq_add_one] at hs
    exact (add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hi zero_le_two)) hs).trans_eq
      (by ring)
  rw [Finset.Ico_eq_empty hn,Finset.sum_empty,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have := harmonic_nonneg_real m
  unfold logTail
  positivity
termination_by n-m

def logLoss (p : Data) (m : ℕ) := (m:ℝ)^(-deltaH p) * Real.log (2*m)

theorem logLoss_pos (p : Data) (hm : 0 < m) : 0 < logLoss p m :=
  mul_pos (by positivity) ((by norm_num : (0:ℝ) < 1/2).trans_le (log2_lower hm))

theorem GramBound.bound (h : GramBound m n D v) (hm : 0 < m) (p : Data) :
    ‖∑ j ∈ Finset.Ico m n, v j‖ ≤ 8*D * logLoss p m := by
  have h₁ := logLoss_pos p hm
  have hd := h.pos
  refine le_of_sq_le_sq ((h.squared hm).trans ((mul_le_mul_of_nonneg_left (logTail_bound hm)
    (sq_nonneg D)).trans ?_)) (by positivity)
  have hh : (m:ℝ)⁻¹ ≤ ((m:ℝ)^(-deltaH p))^2 := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
    unfold deltaH
    push_cast
    linarith [min_le_right p.h 1]
  exact (le_of_eq (show _ = (8*D*Real.log (2*m))^2 * (m:ℝ)⁻¹ by ring)).trans
    ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by unfold logLoss; ring))


end FoldManifolds
