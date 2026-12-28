module
public import Solution.Spectral.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix truncation and the closed range of the cut fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable (p : Data)

theorem cut_apply (hχ : Cutoff p.χ) (u : X) (j : ℕ) :
    cut p u j = u j * p.χ (‖P (j+1) u‖^2 / p.d^2) := by
  apply pack_apply
  apply (lp.memℓp u).mono'
  intro k
  have h := (hχ.2 (‖P (k+1) u‖^2 / p.d^2)).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

theorem abs_cut_le (hχ : Cutoff p.χ) (u : X) (j : ℕ) : |cut p u j| ≤ |u j| := by
  have h := (hχ.2 (‖P (j+1) u‖^2 / p.d^2)).1
  rw [cut_apply p hχ, abs_mul, abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

theorem norm_cut_le (hχ : Cutoff p.χ) (u : X) : ‖cut p u‖ ≤ ‖u‖ :=
  norm_le_of_coords (abs_cut_le p hχ u)

theorem cut_inside (hχ : Cutoff p.χ) (hd : 0 < p.d) {u : X} (hu : ‖u‖ ≤ p.d) :
    cut p u = u := by
  apply eq_of_coords
  intro j
  have h : ‖P (j+1) u‖^2 / p.d^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) ((norm_P_le _ _).trans hu) 2)
  rw [cut_apply p hχ, (hχ.2 _).2.1 h, mul_one]

theorem cut_P (hχ : Cutoff p.χ) (u : X) (n : ℕ) :
    cut p (P n u) = P n (cut p u) := by
  apply eq_of_coords
  intro j
  rw [cut_apply p hχ, P_apply, P_apply n (cut p u), cut_apply p hχ]
  by_cases h : keeps n j
  · have he : P (j+1) (P n u) = P (j+1) u := by
      apply eq_of_coords
      intro k
      by_cases hk : keeps (j+1) k
      · have hk' : keeps n k := by unfold keeps pde at *; omega
        simp only [P_apply, ite_eq_left hk, ite_eq_left hk']
      · simp only [P_apply, ite_eq_right hk]
    rw [he, ite_eq_left h, ite_eq_left h]
  · simp [h]

theorem cut_zero_of_prefix (hχ : Cutoff p.χ) (hd : 0 < p.d) {u : X} {j : ℕ}
    (hj : 2*p.d ≤ ‖P (j+1) u‖) : cut p u j = 0 := by
  have h : 4 ≤ ‖P (j+1) u‖^2 / p.d^2 := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [norm_nonneg (P (j+1) u)])
  rw [cut_apply p hχ, (hχ.2 _).2.2 h, mul_zero]

/-- The last nonzero coefficient in each finite test controls the test's energy. -/
theorem norm_cut_le_two (hχ : Cutoff p.χ) (hd : 0 < p.d) (u : X) :
    ‖cut p u‖ ≤ 2*p.d := by
  apply le_of_sq_le_sq _ (by positivity)
  refine le_of_tendsto (hasSum_sq (cut p u)) (Eventually.of_forall fun s => ?_)
  let t := s.filter (fun j => cut p u j ≠ 0)
  have he : ∑ j ∈ s, (cut p u j)^2 = ∑ j ∈ t, (cut p u j)^2 := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro j hj hn
      have hz : cut p u j = 0 := by simpa [t,hj] using hn
      rw [hz, zero_pow (by decide : 2 ≠ 0)])
  rw [he]
  rcases t.eq_empty_or_nonempty with h|h
  · simp [h, sq_nonneg]
  let m := t.max' h
  have hm := (Finset.mem_filter.mp (t.max'_mem h)).2
  have hlt : ‖P (m+1) u‖ < 2*p.d := lt_of_not_ge fun hle => hm (cut_zero_of_prefix p hχ hd hle)
  refine le_trans ?_ ((sum_sq_le (P (m+1) u) t).trans
    (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2))
  apply Finset.sum_le_sum
  intro j hj
  have hj' : keeps (m+1) j := Or.inr (Nat.lt_succ_of_le (t.le_max' j hj))
  rw [P_apply, ite_eq_left hj']
  exact sq_le_sq.mpr (abs_cut_le p hχ u j)

theorem J_pos (e : ℝ) : 0 < J p e := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem past_bounds (hh : 1/2 < p.h) (e : ℝ) : past p e ∈ Ico (-1) 0 := by
  have hj : 1 ≤ (J p e:ℝ) := by exact_mod_cast J_pos p e
  exact ⟨neg_le_neg (Real.rpow_le_one_of_one_le_of_nonpos hj (by linarith)),
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (by linarith) _)⟩

theorem clock_le (hh : 1/2 < p.h) {e t : ℝ} (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) : |clock p e t| ≤ 2*p.b := by
  have hu : t*e ≤ 3*p.b := (le_div_iff₀ he.1).mp ht.2
  have hl : -1 ≤ t := (past_bounds p hh e).1.trans ht.1
  rw [clock, abs_le]
  constructor <;> linarith [he.2, mul_le_mul_of_nonneg_right hl he.1.le]

theorem cutPoint_bound {C : ℝ} (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p C) (hχ : Cutoff p.χ) (hd : 0 < p.d)
    {e t : ℝ} (he : e ∈ Ioc 0 p.b) (ht : t ∈ Icc (past p e) (last p e))
    (w : E) (s : ℝ) :
    let z := cutPoint p e t w
    ‖(field p z.fst s, field p z.snd s, e)‖ ≤ 2*p.b + C*(2*p.d) := by
  have hb := he.1.trans_le he.2
  have hC := one_pos.trans_le ha.1
  have hu : ∀ u : X, |field p (cut p u) s| ≤ C*(2*p.d) := fun u =>
    (ha.2.1 _ _).trans (mul_le_mul_of_nonneg_left (norm_cut_le_two p hχ hd u) hC.le)
  change ‖(field p (cut p w.fst) s, field p (flat (clock p e t) + cut p w.snd) s, e)‖ ≤ _
  simp only [Prod.norm_mk, Real.norm_eq_abs, max_le_iff, field_add p hh hL, field_flat,
    abs_of_pos he.1]
  exact ⟨(hu _).trans (le_add_of_nonneg_left (by positivity)),
    (abs_add_le _ _).trans (add_le_add (clock_le p hh he ht) (hu _)),
    he.2.trans (by linarith [show 0 < C*(2*p.d) by positivity])⟩

/-- The entire range and its closure fit in the original smooth cube.
The bound applies to all cut fields without a rank restriction. -/
theorem cutRange_of_budget {l : ℕ} {b C D₀ : ℝ} (hh : 1/2 < p.h) (hL : 0 < p.L)
    (ha : AlgebraBound p C) (hχ : Cutoff p.χ) (hd : 0 < p.d) (hb : 0 < p.b)
    (hR : Budget l b D₀ p.R) (h : 2*p.b + C*(2*p.d) ≤ b) : CutRange p := by
  refine ⟨hχ,hd,p.b,hb,fun y hy => hR.2.2.1 y (closure_minimal ?_ isClosed_closedBall hy)⟩
  rintro x ⟨e,he,t,ht,_,_,w,_,s,_,rfl⟩
  exact mem_closedBall_zero_iff.mpr ((cutPoint_bound p hh hL ha hχ hd he ht w s).trans h)

end FoldManifolds
