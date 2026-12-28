module
public import Solution.Elliptic.Patch
public import Solution.Prefix.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two orders of gain in the omitted elliptic frequencies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

def Subrank (n m : ℕ) := ∀ j, keeps n j → keeps m j

@[refl] theorem Subrank.refl (n : ℕ) : Subrank n n := fun _ h => h

theorem Subrank.top (n : ℕ) : Subrank n pde := fun _ _ => Or.inl rfl

theorem Subrank.finite (hn : 0 < n) (hnm : n ≤ m) : Subrank n m :=
  fun _ hj => Or.inr ((hj.resolve_left hn.ne').trans_le hnm)

theorem Subrank.project (hnm : Subrank n m) (x : X) : P n (P m x) = P n x := by
  apply eq_of_coords
  intro j
  by_cases h : keeps n j
  · simp only [P_apply,ite_eq_left h,ite_eq_left (hnm _ h)]
  · simp only [P_apply,ite_eq_right h]

theorem Subrank.retained (hnm : Subrank n m) (h : P n u = u) : P m u = u := by
  apply P_eq_iff.mpr
  exact fun j hj => P_eq_iff.mp h _ (fun h' => hj (hnm j h'))

def inverseScale (p : Data) := lengthFactor p / μ p 1

theorem inverseScale_pos (hL : 0 < p.L) : 0 < inverseScale p :=
  div_pos (lengthFactor_pos p) (μ_pos _ hL one_pos)

theorem two_orders_scale (hL : 0 < p.L) (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n) :
    (q p n)^((s-p.h)/2) / μ p n ≤ inverseScale p * (n:ℝ)^(s-p.h-2) := by
  refine (div_le_div_of_nonneg_right (weight_to_power hL hs hn) (μ_nonneg p n)).trans_eq ?_
  rw [μ_eq_mul_sq p n,inverseScale,Real.rpow_sub (by positivity : (0:ℝ) < n) (s-p.h) 2,Real.rpow_two]
  ring

theorem two_orders_tail (hL : 0 < p.L) (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n)
    (h : ∀ j, n ≤ j → μ p j * |u j| ≤ |v j|) :
    ‖lower p s (u-P n u)‖ ≤ inverseScale p * (n:ℝ)^(s-p.h-2) * ‖v‖ := by
  have hm := μ_pos _ hL hn
  have hq := Real.rpow_pos_of_pos (q_pos p n) ((s-p.h)/2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (two_orders_scale hL hs hn) (norm_nonneg _))
  refine norm_le_of_coords_mul (by positivity) fun j => ?_
  rw [lower_coord p hs.2,lp.coeFn_sub,Pi.sub_apply,P_apply]
  split
  · simp only [sub_self,mul_zero,abs_zero]; positivity
  · next hj =>
    have hnj := le_of_not_gt fun ht => hj (Or.inr ht)
    rw [sub_zero,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos p j) _),div_mul_eq_mul_div]
    have h₁ := Real.rpow_le_rpow_of_nonpos (q_pos p n) (q_mono p hnj)
      (show (s-p.h)/2 ≤ 0 by linarith [hs.2])
    have h₂ : |u j| ≤ |v j| / μ p n := by
      rw [le_div_iff₀ hm,mul_comm]
      exact (mul_le_mul_of_nonneg_right (μ_mono p hnj) (abs_nonneg _)).trans (h _ hnj)
    rw [mul_div_assoc]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) hq.le

theorem Elliptic.coeff (he : Elliptic p m u v) (j : ℕ) :
    μ p j * u j = P m (composeX p p.R.f 0 (pt u v)) j := by
  rw [he.2.2.2,force,composeX,P_apply,pack_apply he.2.2.1.1]

theorem Elliptic.tail (he : Elliptic p m u v) (hL : 0 < p.L)
    (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n) :
    ‖lower p s (u-P n u)‖ ≤ inverseScale p * (n:ℝ)^(s-p.h-2) *
      ‖composeX p p.R.f 0 (pt u v)‖ := by
  apply two_orders_tail hL hs hn
  intro j _
  rw [← abs_of_nonneg (μ_nonneg p j),← abs_mul,he.coeff,P_apply]
  split <;> simp

theorem Elliptic.shifted (he : Elliptic p n u v) (j : ℕ) :
    (μ p j - pb p) * u j = P n (rootLoad p (pt u v)) j := by
  have hr : P n u = u := he.2.1.1
  rw [sub_mul,he.coeff,rootLoad,pt_fst,P_sub,lp.coeFn_sub,Pi.sub_apply,
    show P n (pb p • u) = pb p • P n u from (projectionCL n).map_smul _ _,
    hr,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

theorem Elliptic.shifted_diff (he : Elliptic p n u v) (he' : Elliptic p m u' v')
    (hnm : Subrank n m) (j : ℕ) :
    (μ p j - pb p) * (u-P n u') j =
      P n (rootLoad p (pt u v) - rootLoad p (pt u' v')) j := by
  rw [lp.coeFn_sub,Pi.sub_apply,mul_sub,he.shifted,P_sub,lp.coeFn_sub,Pi.sub_apply]
  congr 1
  rw [← hnm.project (rootLoad p (pt u' v')),P_apply,P_apply]
  split
  · exact he'.shifted j
  · rw [mul_zero]

end FoldManifolds
