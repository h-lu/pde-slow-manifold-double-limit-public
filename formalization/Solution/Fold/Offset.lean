module
public import Solution.Fold.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inversion on the closed left branch, including zero height
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

theorem hpos : 0 < h.H := d.tests.sections.1.trans h.vertical
theorem tpos : 0 < h.T := (abs_nonneg _).trans_lt h.length
theorem zle : h.Z₀ ≤ h.Z := h.room.2.trans h.sub
theorem zslow : h.Z₀ ≤ d.Z := h.zle.trans h.range.2
theorem wide (n : ℕ) (hz : ‖z‖ < h.Z₀) : |h.af n z|+h.T < d.A :=
  (h.width n z hz).trans_le h.withinA

theorem insideA (n : ℕ) (hz : ‖z‖ < h.Z₀) (ht : t ∈ Icc 0 h.T) :
    |h.af n z-t| < h.A := by
  refine (abs_sub _ _).trans_lt (lt_of_le_of_lt ?_ (h.width n z hz))
  rw [abs_of_nonneg ht.1]; exact add_le_add_right ht.2 _

def offset (n : ℕ) (x : ℝ) (z : W) :=
  Classical.epsilon fun t => t ∈ Icc 0 h.T ∧ h.distanceHeight n z t = x

theorem inverse (n : ℕ) (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H)) :
    h.offset n x z ∈ Icc 0 h.T ∧ h.distanceHeight n z (h.offset n x z) = x := by
  refine Classical.epsilon_spec (p := fun t => t ∈ Icc 0 h.T ∧ h.distanceHeight n z t = x) ?_
  have hc := (h.rise_cont (hz.trans_le h.room.2) (h.wide n hz)).sqrt
  refine intermediate_value_Icc h.tpos.le hc ⟨?_,hx.2.le.trans
    (Real.sqrt_le_sqrt (h.reach n z hz).le)⟩
  simpa [FoldPlan.rise,FoldPlan.level] using hx.1

theorem inverse_eq (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H))
    (ht : t ∈ Icc 0 h.T) (he : h.distanceHeight n z t = x) : h.offset n x z = t := by
  obtain ⟨hs,hf⟩ := h.inverse n hz hx
  have hi := h.distance_inverse (hz.trans_le h.room.2) (h.wide n hz) hs ht
  rw [hf,he,sub_self,abs_zero,mul_zero] at hi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

theorem offset_rise (n : ℕ) (hz : ‖z‖ < h.Z₀) (hx : x ∈ Ico 0 (Real.sqrt h.H)) :
    h.rise n z (h.offset n x z) = x^2 := by
  obtain ⟨hs,hf⟩ := h.inverse n hz hx
  rw [← h.distance_sq (hz.trans_le h.room.2) (h.in_range (h.wide n hz) hs),hf]

theorem offset_lipschitz (n : ℕ) (hz : ‖z‖ < h.Z₀) (hz' : ‖z'‖ < h.Z₀)
    (hx : x ∈ Ico 0 (Real.sqrt h.H)) (hx' : x' ∈ Ico 0 (Real.sqrt h.H)) :
    |h.offset n x z - h.offset n x' z'| ≤
      h.distanceCost*(|x-x'|+d.A*h.sqrtCost*‖z-z'‖) := by
  obtain ⟨hs,hs'⟩ := h.inverse n hz hx
  obtain ⟨ht,ht'⟩ := h.inverse n hz' hx'
  have hf := h.distance_field (hz'.trans_le h.room.2) (hz.trans_le h.room.2)
    (h.wide n hz') (h.wide n hz) ht
  have hi := h.distance_inverse (hz.trans_le h.room.2) (h.wide n hz) hs ht
  rw [ht',norm_sub_rev] at hf
  rw [hs'] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ x' _).trans (add_le_add_right hf _)) h.distanceCost_pos.le)

end BranchPlan

end FoldManifolds
