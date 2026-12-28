module
public import Solution.SlowSquare.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform box for the slow component throughout the auxiliary interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem width : 1 ≤ slowWidth p := by
  rw [slowWidth]
  linarith [h.hd,h.he.1,h.he.2]

theorem wpos : 0 < slowWidth p := zero_lt_one.trans_le h.width

theorem lip : 0 ≤ feedbackLip p a :=
  mul_nonneg (mul_nonneg h.ha (productScale_nonneg _)) (by linarith [h.width])

theorem length : 0 < stepLength p e :=
  sub_pos.mpr ((past_bounds p h.hh e).2.trans
    (div_pos (mul_pos (by norm_num) (h.he.1.trans_le h.he.2)) h.he.1))

omit h in
theorem interval (hl : past p e ≤ l) (hu : u ≤ last p e) : u-l ≤ stepLength p e :=
  sub_le_sub hu hl

theorem absorb (hl : past p e ≤ l) (hu : u ≤ last p e) : feedbackLip p a*(u-l) ≤ 1/4 :=
  (mul_le_mul_of_nonneg_left (interval hl hu) h.lip).trans h.small

theorem cost (hl : past p e ≤ l) (hu : u ≤ last p e) :
    (u-l)*(a*productScale p*slowWidth p*slowWidth p) ≤ p.d/4 :=
  (mul_le_mul_of_nonneg_right (interval hl hu)
    (mul_nonneg (mul_nonneg (mul_nonneg h.ha (productScale_nonneg _)) h.wpos.le)
      h.wpos.le)).trans h.room

theorem size (ht : t ∈ stepInterval p e) (hw : ‖w‖ ≤ 2*p.d) :
    ‖flat (clock p e t)+w‖ ≤ slowWidth p := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_flat,slowWidth]
  linarith [clock_le p h.hh h.he ht]

theorem cut_field (ht : t ∈ stepInterval p e) (Y : Path) :
    ‖(cutPoint p e t (Y t)).snd‖ ≤ slowWidth p :=
  h.size ht (norm_cut_le_two p h.cut h.hd _)

theorem cut_load (ht : t ∈ stepInterval p e)
    (hw : extendedRhs p n e t (Y t) (F t)) :
    ‖(F t).snd‖ ≤ a*productScale p*slowWidth p*slowWidth p := by
  rw [h.force hw]
  exact (slowProduct_norm h.hh h.hL h.ha _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.cut_field ht Y)
      (mul_nonneg h.ha (productScale_nonneg _))) (h.cut_field ht Y) (norm_nonneg _)
        (mul_nonneg (mul_nonneg h.ha (productScale_nonneg _)) h.wpos.le))

end SlowBox

end FoldManifolds
