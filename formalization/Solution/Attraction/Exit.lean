module
public import Solution.Temporal.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time and state at the two distinct exit sections along a matched pair
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

namespace TrackPlan
variable (q : TrackPlan p l K b C M H)
variable {v' : ℝ}

def endFactor := q.factor + (1+passageLip p l b C)/q.c*q.factor
def total := max (max q.factor q.follow) q.endFactor

theorem total_pos : 0 < q.total :=
  q.factor_pos.trans_le (le_trans (le_max_left _ _) (le_max_left _ _))

theorem end_le (hr : 0 ≤ R) {X Y : Path} {i j : ℝ}
    (hh : ‖X (min i j)-Y (min i j)‖ ≤ q.factor*R)
    (ht : q.c*|i-j| ≤ q.factor*R)
    (hx : j ≤ i → ‖X i-X j‖ ≤ passageLip p l b C*(i-j))
    (hy : i ≤ j → ‖Y j-Y i‖ ≤ passageLip p l b C*(j-i)) :
    |i-j| + ‖X i-Y j‖ ≤ q.total*R := by
  have hi : ‖X i-Y j‖ ≤ passageLip p l b C*|i-j| + q.factor*R := by
    rcases le_total j i with h|h
    · rw [min_eq_right h] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (X j) _).trans (add_le_add (hx h) hh)
    · rw [min_eq_left h] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (Y i) _).trans
        (add_le_add hh (by rw [norm_sub_rev]; exact hy h))
  have hc := q.adjust.force.time_pos
  have hd := mul_le_mul_of_nonneg_left ht
    (div_pos (show 0 < 1+passageLip p l b C by positivity) q.band.pos).le
  rw [← mul_assoc,div_mul_cancel₀ _ q.band.pos.ne'] at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show q.endFactor ≤ q.total from
    le_max_right _ _) hr)
  unfold endFactor
  linarith only [hi,hd]

variable {q}
theorem Goes.temporal (h : q.Goes n e Y t u) (he : q.Small e) (hs : 1 ≤ s) (ht : s ≤ t) :
    ‖Y t-Y s‖ ≤ passageLip p l b C*(t-s) :=
  q.adjust.force.uncut_time ⟨he.1.1,he.1.2.trans q.crossing.entry⟩ h.path h.passage.test
    (fun _ hr => ⟨(h.passage.inside _ hr).1.le,(h.passage.inside _ hr).2.le⟩) hs
    ⟨ht,h.passage.exit.2.le⟩

theorem Match.exit (h : q.Match n e m w X₀ z Y t v v') (he : q.Small e)
    (hι : q.Radius s ι) (hd : ‖X₀-Hgraph m w‖ ≤ ι) :
    |t-leafEnd m z| + ‖Y t-FoldManifolds.leaf m z (leafEnd m z)‖ ≤
      q.total*Real.exp (-q.exponent/e)*‖X₀-Hgraph m w‖ := by
  have h₀ := q.band.stable_large ⟨he.1.1,he.2.1⟩
  have ht := h.physical.passage.exit.2.trans h.physical.before
  have hi := h.late he ⟨le_min h.physical.after.le h.leaf.after.le,
    (min_le_left t (leafEnd m z)).trans ht.le⟩
  rw [mul_assoc] at hi ⊢
  have hh := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.exponent_pos.le) he.1.1.le)
  have hr := (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans hd) q.factor_pos.le).trans_lt
      (show q.factor*ι < p.ρ/2 from (lt_min_iff.mp hι.close).2)
  exact q.end_le (by positivity) hi
    (hit_difference h.physical.passage h.leaf.passage q.band.pos hi hr)
    (h.physical.temporal he (h₀.trans h.leaf.after.le))
    (h.leaf.temporal he (h₀.trans h.physical.after.le))

end TrackPlan

end FoldManifolds
