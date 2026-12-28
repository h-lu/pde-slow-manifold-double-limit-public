module
public import Solution.Fold.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform inverse estimate for the square root of the height on the left branch
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace FoldPlan
variable (h : FoldPlan d) {a a' t t' : ℝ} {z z' : W} {n : ℕ}

variable {s T : ℝ}

def rise (n : ℕ) (z : W) (t : ℝ) := d.B n (par (h.af n z - t) z) - h.level n z
def distanceHeight (n : ℕ) (z : W) (t : ℝ) := Real.sqrt (h.rise n z t)

theorem in_range (hT : |h.af n z| + T < d.A) (ht : t ∈ Icc 0 T) :
    |h.af n z-t| < d.A :=
  (abs_sub _ _).trans_lt ((add_le_add_right (by rw [abs_of_nonneg ht.1]; exact ht.2 : |t| ≤ T) _).trans_lt hT)

theorem rise_derivative (hz : ‖z‖ < h.rad) (ht : |h.af n z-t| < d.A) :
    HasDerivAt (h.rise n z) (-horizontal (d.B n) (par (h.af n z-t) z)) t := by
  have hd := (horizontal_deriv (h.jets n) (h.inside ht hz)).comp t
    ((hasDerivAt_id' t).const_sub (h.af n z))
  simpa only [mul_neg_one] using! hd.sub_const (h.level n z)

theorem rise_cont (hz : ‖z‖ < h.rad) (hT : |h.af n z| + T < d.A) :
    ContinuousOn (h.rise n z) (Icc 0 T) :=
  fun _ ht => (h.rise_derivative hz (h.in_range hT ht)).continuousAt.continuousWithinAt

theorem rise_increase (hz : ‖z‖ < h.rad) (hT : |h.af n z| + T < d.A)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    h.c/2 * (t^2-s^2) ≤ h.rise n z t - h.rise n z s := by
  let f := fun r => h.rise n z r - h.c/2*(r*r)
  let g := fun r => -horizontal (d.B n) (par (h.af n z-r) z) - h.c*r
  have hd (r) (hr : r ∈ Icc 0 T) : HasDerivAt f (g r) r := by
    have hh := (h.rise_derivative hz (h.in_range hT hr)).fun_sub
      (((hasDerivAt_id' r).fun_mul (hasDerivAt_id' r)).const_mul (h.c/2))
    convert hh using 1
    unfold g; ring
  have hm : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) (fun r hr => ?_)
    have hr' : r ∈ Icc 0 T := interior_subset hr
    have hi := h.slope_increase n hz (h.in_range hT hr') (h.minimizer n hz).1
      (sub_le_self _ hr'.1)
    rw [(h.minimizer n hz).2,sub_sub_cancel] at hi
    unfold g; linarith
  have he := hm hs ht hst
  unfold f at he; linarith

theorem distance_formula (hz : ‖z‖ < h.rad) (ht : |h.af n z-t| < d.A) (hp : 0 ≤ t) :
    h.distanceHeight n z t = t*Real.sqrt (h.quotient n z t) := by
  rw [distanceHeight,rise,h.factorization hz ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]

theorem distance_sq (hz : ‖z‖ < h.rad) (ht : |h.af n z-t| < d.A) :
    h.distanceHeight n z t ^ 2 = h.rise n z t := by
  apply Real.sq_sqrt
  rw [rise,h.factorization hz ht]
  exact mul_nonneg (sq_nonneg _) ((half_pos h.cpos).le.trans (h.quotient_bounds hz ht).1)

theorem distance_upper (hz : ‖z‖ < h.rad) (ht : |h.af n z-t| < d.A) (hp : 0 ≤ t) :
    h.distanceHeight n z t ≤ t*Real.sqrt (h.C/2) := by
  rw [h.distance_formula hz ht hp]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.quotient_bounds hz ht).2) hp

def distanceCost := Real.sqrt (h.C/2) / (h.c/2)
theorem distanceCost_pos : 0 < h.distanceCost :=
  div_pos (Real.sqrt_pos.mpr (half_pos h.pos)) (half_pos h.cpos)

theorem distance_lower (hz : ‖z‖ < h.rad) (hT : |h.af n z| + T < d.A)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    t-s ≤ h.distanceCost*(h.distanceHeight n z t-h.distanceHeight n z s) := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp
  have hp := add_pos_of_pos_of_nonneg (hs.1.trans_lt hlt) hs.1
  have hi := h.rise_increase hz hT hs ht hlt.le
  have hm := Real.sqrt_le_sqrt (show h.rise n z s ≤ h.rise n z t from
    sub_nonneg.mp ((mul_nonneg (half_pos h.cpos).le (sub_nonneg.mpr
      (pow_le_pow_left₀ hs.1 hlt.le 2))).trans hi))
  rw [← h.distance_sq hz (h.in_range hT ht),← h.distance_sq hz (h.in_range hT hs),
    sq_sub_sq,sq_sub_sq] at hi
  have hu := mul_le_mul_of_nonneg_right (add_le_add
    (h.distance_upper hz (h.in_range hT ht) ht.1)
    (h.distance_upper hz (h.in_range hT hs) hs.1)) (sub_nonneg.mpr hm)
  rw [distanceCost,div_mul_eq_mul_div,le_div_iff₀ (half_pos h.cpos)]
  apply (mul_le_mul_iff_right₀ hp).mp
  change h.distanceHeight n z s ≤ h.distanceHeight n z t at hm
  unfold distanceHeight at *
  linarith

end FoldPlan

end FoldManifolds
