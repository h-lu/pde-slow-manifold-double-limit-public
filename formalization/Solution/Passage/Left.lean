module
public import Solution.Passage.Exit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of the short left extension and its strict velocity lower bound
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V c e η l t u r D : ℝ} {L K : NNReal} {y : ℝ → ℝ}

theorem past_short (hh : 1/2 < p.h) (hB : 1 ≤ p.B) (he : 0 < e) :
    past p e ∈ Icc (-(e^2)) 0 := by
  have hj : 1 ≤ (J p e : ℝ) := by exact_mod_cast J_pos p e
  have hk : e⁻¹ ≤ (J p e:ℝ) := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_right hB he.le).trans
      ((show p.B/e ≤ Real.exp (p.B/e) by linarith [Real.add_one_le_exp (p.B/e)]).trans (J_lower p e))
  have hu : (J p e:ℝ)⁻¹ ≤ e := by
    simpa using (one_div_le_one_div_of_le (inv_pos.mpr he) hk)
  refine ⟨neg_le_neg ?_,(past_bounds p hh e).2.le⟩
  calc
    _ ≤ (J p e:ℝ)^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hj (by linarith)
    _ = ((J p e:ℝ)⁻¹)^2 := by rw [Real.rpow_neg (by positivity),Real.rpow_two,inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hu 2

theorem ScalarControl.left (h : ScalarControl p A V c η L K)
    (he : e ∈ Ioc 0 η) (he' : e ≤ 1) (hv : p.b + e ≤ V)
    (hy : BlockOrbit p A V e l y) (ha : |y 0| + L*e^2 < r) (hr : r ≤ A)
    (hi : entryRoot p e (y 0)) (hk : K*(L+1)*e ≤ baseSlope p-c)
    (hl : -(e^2) ≤ l) (ht : t ∈ Icc l 0) :
    |y t| < r ∧ HasDerivAt y (p.R.f (y t,clock p e t,e)) t ∧ e*c ≤ deriv y t := by
  have hp := he.1
  have hb := h.sections.1
  have he₀ : e ∈ Icc (-η) η := ⟨by linarith [h.small],he.2⟩
  have hz : 0 ≤ testEnd p e := (testEnd_mem hb hp).1.le
  have ht' : t ∈ Icc l (testEnd p e) := ⟨ht.1,ht.2.trans hz⟩
  have h₀ : (0:ℝ) ∈ Icc l (testEnd p e) := ⟨hy.left.2,hz⟩
  have hm : |t| ≤ e^2 := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
  have hu : |y t - y 0| ≤ L*e^2 := by
    have hu := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ hs => (hy.ode _ hs).hasDerivWithinAt)
      (fun _ _ => h.size _ (h.point he₀ _ _)) h₀ ht'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg)
  have hy' : |y t| < r := by linarith [abs_sub_abs_le_abs_sub (y t) (y 0)]
  have hc : |clock p e t - p.b| ≤ e^2 := by
    rw [clock,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) he').trans hm
  have htv : |clock p e t| ≤ V := by
    have hv' := abs_sub_abs_le_abs_sub (clock p e t) p.b
    rw [abs_of_pos hb] at hv'
    nlinarith
  have hta := abs_le.mp (hy'.le.trans hr)
  have htb : p.b ∈ Icc (-V) V := abs_le.mp (by rw [abs_of_pos hb]; exact h.vertical.le)
  have hya : y 0 ∈ Icc (-A) A := abs_le.mp (by linarith [show 0 ≤ (L:ℝ)*e^2 by positivity])
  have ht₀ := hy.restore ht' (abs_le.mpr hta) htv
  refine ⟨hy',ht₀,?_⟩
  have hL := h.lipschitz.dist_le_mul (y t,clock p e t,e) ⟨hta,abs_le.mp htv,he₀⟩
    (y 0,p.b,e) ⟨hya,htb,he₀⟩
  simp only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (clock p e t-p.b)),Real.dist_eq,hi.2,mul_div_assoc] at hL
  have hM : max |y t-y 0| |clock p e t-p.b| ≤ (L+1)*e^2 :=
    max_le (by linarith [sq_nonneg e]) (by linarith [show 0 ≤ (L:ℝ)*e^2 by positivity])
  have h₁ := hL.trans (mul_le_mul_of_nonneg_left hM K.coe_nonneg)
  rw [ht₀.deriv]
  unfold baseSlope at hk
  linarith [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right hk hp.le]


end FoldManifolds
