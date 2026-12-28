module
public import Solution.Window.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix cutoff stability on the entire descending Hilbert scale
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {s : ℝ} {K : NNReal}

theorem rowFactor_range (hχ : Cutoff p.χ) (x : X) (j : ℕ) :
    rowFactor p x j ∈ Icc 0 1 := (hχ.2 _).1

theorem cut_abs_diff_aux (hχ : Cutoff p.χ) (x y : X) (j : ℕ)
    (hx : ‖P (j+1) x‖ < 2*p.d) :
    |cut p x j - cut p y j| ≤ |x j - y j| +
      |rowFactor p x j - rowFactor p y j| * (mask p x j + mask p y j) := by
  have ht := rowFactor_range hχ y j
  have he : cut p x j - cut p y j =
      (x j - y j)*rowFactor p y j + (rowFactor p x j - rowFactor p y j)*x j := by
    rw [cut_apply p hχ,cut_apply p hχ,rowFactor,rowFactor]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  · rw [abs_mul,mask_apply p x j,ite_eq_left hx]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mask_nonneg _ _ _)) (abs_nonneg _)

theorem cut_abs_diff (hχ : Cutoff p.χ) (hd : 0 < p.d) (x y : X) (j : ℕ) :
    |cut p x j - cut p y j| ≤ |x j - y j| +
      |rowFactor p x j - rowFactor p y j| * (mask p x j + mask p y j) := by
  rcases lt_or_ge ‖P (j+1) x‖ (2*p.d) with hx|hx
  · exact cut_abs_diff_aux hχ x y j hx
  rcases lt_or_ge ‖P (j+1) y‖ (2*p.d) with hy|hy
  · rw [abs_sub_comm,abs_sub_comm (x j), abs_sub_comm (rowFactor p x j),add_comm (mask p x j)]
    exact cut_abs_diff_aux hχ y x j hy
  rw [cut_zero_of_prefix p hχ hd hx,cut_zero_of_prefix p hχ hd hy,sub_self,abs_zero]
  exact add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
    (add_nonneg (mask_nonneg _ _ _) (mask_nonneg _ _ _)))

theorem lower_prefix_weight (hs : s ≤ p.h) (x : X) (j : ℕ) :
    (q p j)^((s-p.h)/2)*‖P (j+1) x‖ ≤ ‖lower p s x‖ := by
  have hq := Real.rpow_pos_of_pos (q_pos p j) ((s-p.h)/2)
  rw [← abs_of_pos hq,← Real.norm_eq_abs,← norm_smul]
  apply norm_le_of_coords
  intro k
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,P_apply,lower_coord p hs]
  split
  · next hk =>
    have hkj : k ≤ j := by unfold keeps pde at hk; omega
    rw [abs_mul,abs_mul,abs_of_pos hq,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (q_pos p k) (q_mono p hkj) (by linarith)) (abs_nonneg _)
  · rw [mul_zero,abs_zero]; exact abs_nonneg _

def absX (x : X) : X := pack fun j => |x j|

@[simp] theorem absX_apply (x : X) (j : ℕ) : absX x j = |x j| :=
  pack_apply ((lp.memℓp x).mono' (fun k => by simp [Real.norm_eq_abs])) _

@[simp] theorem norm_absX (x : X) : ‖absX x‖ = ‖x‖ :=
  le_antisymm (norm_le_of_coords fun j => by simp) (norm_le_of_coords fun j => by simp)

theorem cut_lipschitz (hχ : Cutoff p.χ) (hK : ProfileBound p.χ K) (hd : 0 < p.d)
    (hs : s ≤ p.h) (x y : X) :
    ‖lower p s (cut p x - cut p y)‖ ≤ (1 + 4*(K:ℝ)) * ‖lower p s (x-y)‖ := by
  let u := lower p s (x-y)
  let b := ((K:ℝ)/p.d) * ‖u‖
  have hb : 0 ≤ b := by unfold b; positivity
  have h₀ : ‖lower p s (cut p x - cut p y)‖ ≤ ‖absX u + b • (mask p x + mask p y)‖ := by
    apply norm_le_of_coords
    intro j
    let a := (q p j)^((s-p.h)/2)
    have ha : 0 < a := Real.rpow_pos_of_pos (q_pos _ _) _
    have h₁ : a * |rowFactor p x j - rowFactor p y j| ≤ b := by
      refine (mul_le_mul_of_nonneg_left (rowFactor_diff hK hd x y j) ha.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (lower_prefix_weight hs (x-y) j) (by positivity)
    have h₂ : |u j| = a * |x j - y j| := by
      rw [show u = lower p s (x-y) from rfl,lower_coord p hs,lp.coeFn_sub,
        Pi.sub_apply,abs_mul,abs_of_pos ha]
    refine le_trans ?_ (le_abs_self _)
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,absX_apply,h₂]
    rw [lower_coord p hs,lp.coeFn_sub,Pi.sub_apply,abs_mul,abs_of_pos ha]
    apply (mul_le_mul_of_nonneg_left (cut_abs_diff hχ hd x y j) ha.le).trans
    rw [mul_add,← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁
      (add_nonneg (mask_nonneg _ _ _) (mask_nonneg _ _ _)))
  refine (h₀.trans (norm_add_le _ _)).trans ?_
  rw [norm_absX,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  have hm := (norm_add_le (mask p x) (mask p y)).trans
    (add_le_add (norm_mask hd x) (norm_mask hd y))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hb)).trans ?_
  change ‖u‖ + b * _ ≤ (1+4*(K:ℝ))*‖u‖
  unfold b
  field_simp
  exact le_of_eq (by ring)

theorem cut_continuous (hχ : Cutoff p.χ) (hd : 0 < p.d) : Continuous (cut p) := by
  obtain ⟨K,hK⟩ := hχ.profile_bound
  have h : LipschitzWith (1+4*K) (cut p) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [dist_eq_norm] using cut_lipschitz hχ hK hd (s := p.h) le_rfl x y
  exact h.continuous


end FoldManifolds
