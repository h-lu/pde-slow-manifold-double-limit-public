module
public import Solution.Reentry.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading the physical pulse from the exact slow terminal data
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
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}

/-- The integrated quadratic response of the free packet, specified in stored
coordinates. The zero row is included. -/
def Encodes (p : Data) (e a : ℝ) (w v : X) :=
  let y := freeHeat (slowRate p e) 0 w
  ∀ j < J p e, delivered (slowRate p e) 0 (last p e)
      (fun t => slowProduct p pde a (y t) (y t)) j = shortHeat p e v j

def packetCost (p : Data) (a d : ℝ) (w : X) :=
  feedbackLip p a * ‖w‖ * (‖lower p (-p.h) w‖/d)

def fluxLoss (p : Data) (e a : ℝ) := weakBlockGain p e * (feedbackLip p a*stepLength p e)

/-- A physical response with prescribed low data at the final edge. -/
structure Echo (p : Data) (e a d : ℝ) (x y z L : ℝ → X) (w : X) : Prop where
  box : SlowBox p e a
  width : p.L = Real.pi
  rate : 0 < d
  decay : 1/d ≤ stepLength p e
  physical : SlowBranch p pde e a 0 (last p e) x
  base : SlowBranch p pde e a (past p e) (last p e) y
  shifted : SlowBranch p pde e a (past p e) (last p e) z
  pulse : SlowLinear p pde e a 0 (last p e) (selfPotential p e y) L
  size : ‖w‖ ≤ 1
  tail : ∀ j, d ≤ slowRate p e j + -(e*M p e) ∨ w j = 0
  raw : (x-y) 0 = w
  start : L 0 = w
  terminal : ∀ j < J p e, L (last p e) j = 0
  ending : ∀ j < J p e, x (last p e) j = z (last p e) j

namespace Echo
variable (h : Echo p e a d x y z L w)
include h

theorem change : SlowLinear p pde e a (past p e) (last p e)
    (slowPotential p e z y) (z-y) := h.shifted.change h.base h.box

theorem edge (ht : t ∈ Icc 0 (last p e)) :
    ‖(z-y) t‖ ≤ 2*‖(z-y) (past p e)‖ :=
  h.change.uniform h.box le_rfl le_rfl
    (Icc_subset_Icc_left (past_bounds p h.box.hh e).2.le ht)

theorem mode (hv : Encodes p e a w v) (hj : j < J p e) :
    |(q p j)^(-p.h) * ((z-y) 0 j - shortHeat p e v j)| ≤
      feedbackLip p a*stepLength p e*(12*‖(z-y) (past p e)‖ + 28*packetCost p a d w) := by
  have ht := (past_bounds p h.box.hh e).2.le
  have hi := h.box.test ht le_rfl h.rate h.decay (i := -p.h)
    ⟨le_rfl,by linarith [h.box.hh]⟩ h.physical
    (h.base.restrict ht h.physical.ode.order le_rfl)
    (h.shifted.restrict ht h.physical.ode.order le_rfl) h.pulse
    (h.raw.symm ▸ h.size) (by rw [h.raw]; exact h.tail) (h.start.trans h.raw.symm)
    h.terminal h.ending (fun _ hr => h.edge hr)
  have hm := hi.transfer (j := j) hj
  rw [h.raw,show (-p.h-p.h)/2 = -p.h by ring,hv j hj,← mul_assoc (6:ℝ),
    show (6:ℝ)*2 = 12 by norm_num] at hm
  exact hm

theorem early (j : ℕ) :
    |(q p j)^(-p.h) * ((z-y) 0 j - shortHeat p e ((z-y) (past p e)) j)| ≤
      2*(feedbackLip p a*stepLength p e)*‖(z-y) (past p e)‖ := by
  have hl := h.physical.ode.order
  have hm := h.change.approx h.box le_rfl le_rfl (i := -p.h)
    ⟨le_rfl,by linarith [h.box.hh]⟩ (show (0:ℝ) ∈ stepInterval p e from
      ⟨(past_bounds p h.box.hh e).2.le,hl⟩)
  have hx := (coord_le _ j).trans hm.2
  have hj := slowRate_nonneg p h.box.he.1.le
  have hp := neg_nonneg.mpr (past_bounds p h.box.hh e).2.le
  have hh : -p.h ≤ p.h := by linarith [h.box.hh]
  rw [lp.coeFn_sub,Pi.sub_apply,zero_sub,fieldHeat_apply hj hp,lower_coord p hh,
    lower_coord p hh,show (-p.h-p.h)/2 = -p.h by ring,mul_left_comm,
    ← mul_sub] at hx
  rw [shortHeat,fieldHeat_apply hj hp]
  exact hx.trans (mul_le_mul_of_nonneg_left (norm_lower_le p hh _)
    (mul_nonneg (by norm_num) (mul_nonneg h.box.lip h.box.length.le)))

end Echo

end FoldManifolds

