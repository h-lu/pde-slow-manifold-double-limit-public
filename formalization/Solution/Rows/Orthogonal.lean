module
public import Solution.Rows.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal fast and slow rows and square summation of the possible resonances
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {v : ℕ → B}
  {u : ℕ → X} {S : ℕ → ℕ → Prop}

theorem orthogonal_norm_sum (f : Finset ℕ)
    (hi : ∀ j ∈ f, ∀ k ∈ f, j ≠ k → inner ℝ (v j) (v k) = 0) :
    ‖∑ j ∈ f, v j‖^2 = ∑ j ∈ f, ‖v j‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [inner_sum,Finset.sum_eq_single_of_mem j hj (fun k hk h => hi j hj k hk h.symm),
    real_inner_self_eq_norm_sq]

theorem selection_norm_sum (f : Finset ℕ) (u : ℕ → X)
    (hd : ∀ j ∈ f, ∀ k ∈ f, ∀ r, S j r → S k r → j = k) :
    ‖∑ j ∈ f, selectRows (S j) (u j)‖^2 = ∑ j ∈ f, ‖selectRows (S j) (u j)‖^2 := by
  apply orthogonal_norm_sum
  intro j hj k hk hne
  refine (coord_inner _ _).unique (hasSum_zero.congr_fun fun r => ?_)
  rw [selectRows_apply,selectRows_apply]
  by_cases h : S j r
  · rw [ite_eq_right (show ¬S k r from fun hk' => hne (hd j hj k hk r h hk')),mul_zero]
  rw [ite_eq_right h,zero_mul]

theorem CloseFast.column_unique (hL : 0 < p.L) (he : 0 < e)
    (h : CloseFast p e j n) (h' : CloseFast p e k n) : j = k := by
  have hn {a b : ℕ} (ha : CloseFast p e a n) (hb : CloseFast p e b n) (hlt : a < b) : False := by
    have hs : (a:ℝ)+1 ≤ b := by exact_mod_cast hlt
    have h₁ := (abs_lt.mp ((CloseFast.iff hL).mp ha)).2
    have h₂ := (abs_lt.mp ((CloseFast.iff hL).mp hb)).1
    have h₃ : (a:ℝ)^2 + ((a:ℝ)+b)/4 ≤ (b:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (a:ℝ)+b by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₃ he.le]
  exact le_antisymm (le_of_not_gt (hn h' h)) (le_of_not_gt (hn h h'))

theorem fast_orthogonal (hL : 0 < p.L) (he : 0 < e) (f : Finset ℕ) (u : ℕ → X) :
    ‖∑ j ∈ f, selectRows (CloseFast p e j) (u j)‖^2 =
      ∑ j ∈ f, ‖selectRows (CloseFast p e j) (u j)‖^2 :=
  selection_norm_sum f u (fun _ _ _ _ _ ha hb => ha.column_unique hL he hb)

theorem slow_orthogonal (f : Finset ℕ) (u : ℕ → X) :
    ‖∑ j ∈ f, selectRows (· = j) (u j)‖^2 = ∑ j ∈ f, |u j j|^2 := by
  rw [selection_norm_sum (S := fun j i => i = j) f u
    (fun _ _ _ _ _ ha hb => ha.symm.trans hb)]
  simp only [selectRows_single_norm]

theorem rowSeries_interval (hh : 1/2 < p.h) (hm : 0 < m) (n : ℕ) :
    ∑ j ∈ Finset.Ico m n, (rowDecay p j)^2 ≤ (seriesConstant p * (m:ℝ)^(-deltaH p))^2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [add_comm m] using rowSeries_bound hh hm (n-m)

theorem close_rows (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e) (hm : 0 < m) (hD : 0 ≤ D)
    (hv : ∀ j ∈ Ico m n, ‖selectRows (CloseFast p e j) (u j)‖ ≤ D*rowDecay p j) :
    ‖∑ j ∈ Finset.Ico m n, selectRows (CloseFast p e j) (u j)‖ ≤
      D * (seriesConstant p * (m:ℝ)^(-deltaH p)) := by
  have hs : 0 ≤ seriesConstant p := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [fast_orthogonal hL he,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rowSeries_interval hh hm n) (sq_nonneg D))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hv _ (Finset.mem_Ico.mp hj)) _


end FoldManifolds

