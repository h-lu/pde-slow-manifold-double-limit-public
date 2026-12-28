module
public import Solution.Recovery.Moment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering past data from the low terminal rows
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t H K a : ℝ} {Y F : Path} {y z : E}

theorem sqSpeed_neg (k x f : ℝ) : -sqSpeed k x f ≤ 2*(k*x^2) + x^2 + f^2 := by
  unfold sqSpeed
  linear_combination sq_nonneg (x+f)

theorem massSpeed_neg (p : Data) (e : ℝ) (m : ℕ) (y z : E) :
    -(∑ j ∈ Finset.range m, energySpeed j p e y z) ≤
      2*moment p e m y + ‖y‖^2 + ‖z‖^2 := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mass_le m y)) (mass_le m z))
  unfold mass moment
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold rowMoment rowEnergy energySpeed
  linear_combination sqSpeed_neg (μ p j) (y.fst j) (z.fst j) +
    sqSpeed_neg (e*μ p j) (y.snd j) (z.snd j)

theorem Evolution.backward_mass (h : Evolution p n e l u Y F)
    (ha : ∀ r ∈ Ioo l u, ∀ m, 2*moment p e m (Y r) + ‖Y r‖^2 + ‖F r‖^2 ≤ a*‖Y r‖^2)
    (ht : t ∈ Icc l u) :
    ‖Y l‖^2 ≤ Real.exp (a*(t-l))*‖Y t‖^2 := by
  let w := fun r => Real.exp (a*r)
  have hw : Continuous w := (continuous_const.mul continuous_id').rexp
  have hi := integral_mass_error h.2.1 (w := fun r => w r*a)
    (hw.mul continuous_const).continuousOn ht
  have hm (m : ℕ) : w t * (-mass m (Y t)) ≤ w l * (-mass m (Y l)) +
      ∫ r in l..t, w r*a * (‖Y r‖^2 - mass m (Y r)) := by
    have hc := (mass_continuous m).comp_continuousOn h.2.1
    refine le_integral_of_deriv (x := fun r => w r * (-mass m (Y r)))
      (hw.continuousOn.mul hc.neg)
      ((hw.mul continuous_const).continuousOn.mul ((h.2.1.norm.fun_pow 2).sub hc)) ?_ ht
    intro r hr
    refine ⟨_,?_,(exp_rate_deriv a r).mul (h.mass_deriv hr m).neg⟩
    have hb := (massSpeed_neg p e m (Y r) (F r)).trans (ha r hr m)
    unfold w
    linear_combination Real.exp (a*r) * hb
  have ht' := le_of_tendsto_of_tendsto ((mass_tendsto (Y t)).neg.const_mul (w t))
    (((mass_tendsto (Y l)).neg.const_mul (w l)).add hi) (Eventually.of_forall hm)
  simp only [mul_neg,add_zero,neg_le_neg_iff] at ht'
  have he := mul_le_mul_of_nonneg_left ht' (Real.exp_pos (-(a*l))).le
  unfold w at he
  rwa [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul,show -(a*l)+a*t = a*(t-l) by ring] at he

def backRate (H K l u : ℝ) : ℝ := 2*(H+K*(u-l)) + 1 + K

theorem Evolution.backward_growth (h : Evolution p n e l u Y F) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hf : ∀ r ∈ Icc l u, ‖F r‖^2 ≤ K*‖Y r‖^2)
    (hi : ∀ᶠ m in atTop, moment p e m (Y l) ≤ H * mass m (Y l))
    (ht : t ∈ Icc l u) :
    ‖Y l‖^2 ≤ Real.exp (backRate H K l u * (t-l))*‖Y t‖^2 := by
  apply h.backward_mass _ ht
  intro r hr m
  have hr' := Ioo_subset_Icc_self hr
  have hm := h.moment_bound he hf hi hr' m
  have hb := hm.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr'.2 l) hK)) (sq_nonneg _))
  unfold backRate
  linear_combination 2*hb + hf r hr'

def lowRows (p : Data) (e R : ℝ) (y z : E) : Prop :=
  ∀ j, (μ p j < R → y.fst j = z.fst j) ∧ (e*μ p j < R → y.snd j = z.snd j)

theorem lowRows.bound (he : 0 ≤ e) (hR : 0 ≤ a) (hl : lowRows p e a y z)
    (j : ℕ) : a * rowEnergy j y ≤ rowMoment p e j y + a * rowEnergy j z := by
  have aux (k x v : ℝ) (hk : 0 ≤ k) (hx : k < a → x = v) :
      a*x^2 ≤ k*x^2 + a*v^2 := by
    rcases lt_or_ge k a with h|h
    · rw [hx h]
      exact le_add_of_nonneg_left (mul_nonneg hk (sq_nonneg _))
    · exact (mul_le_mul_of_nonneg_right h (sq_nonneg x)).trans
        (le_add_of_nonneg_right (mul_nonneg hR (sq_nonneg _)))
  unfold rowEnergy rowMoment
  linear_combination aux _ _ _ (μ_nonneg p j) (hl j).1 +
    aux _ _ _ (mul_nonneg he (μ_nonneg p j)) (hl j).2

theorem lowRows.control (he : 0 ≤ e) (hR : 0 ≤ a) (hl : lowRows p e a y z)
    (hm : ∀ m, moment p e m y ≤ (a-1)*‖y‖^2) :
    ‖y‖^2 ≤ a*‖z‖^2 := by
  have hh : a*‖y‖^2 ≤ (a-1)*‖y‖^2 + a*‖z‖^2 := by
    apply le_of_tendsto ((mass_tendsto y).const_mul a)
    refine Eventually.of_forall fun m => ?_
    apply le_trans _ (add_le_add (hm m) (mul_le_mul_of_nonneg_left (mass_le m z) hR))
    unfold mass moment
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hl.bound he hR j
  linarith

theorem Evolution.recover (h : Evolution p n e l u Y F) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hf : ∀ r ∈ Icc l u, ‖F r‖^2 ≤ K*‖Y r‖^2)
    (hi : ∀ᶠ m in atTop, moment p e m (Y l) ≤ H * mass m (Y l))
    (hR : 0 ≤ a) (hgap : H+K*(u-l)+1 ≤ a) (hl : lowRows p e a (Y u) z) :
    ‖Y l‖^2 ≤ Real.exp (backRate H K l u * (u-l)) * (a*‖z‖^2) := by
  have hu := right_mem_Icc.mpr h.1
  refine (h.backward_growth he hK hf hi hu).trans
    (mul_le_mul_of_nonneg_left (hl.control he hR ?_) (Real.exp_pos _).le)
  intro m
  exact (h.moment_bound he hf hi hu m).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end FoldManifolds
