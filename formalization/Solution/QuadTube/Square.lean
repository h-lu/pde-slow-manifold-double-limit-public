module
public import Solution.QuadTube.Gate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion of the square into mean and nonconstant modes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}

namespace QuadCase
variable (h : QuadCase p)
include h

theorem square_split (a : ℝ) (v : X) :
    reactionSquare p (flat a + v) = flat (a^2) + (2*a) • v + mulX p v v := by
  rw [reactionSquare,mulX_add_left h.hh h.length,mulX_flat h.hh h.length,smul_add,
    mulX_add_right h.hh h.length,mulX_comm p v (flat a),mulX_flat h.hh h.length,
    show flat (a^2) = a • flat a from by rw [sq]; exact flatLI.map_smul a a,
    two_mul,add_smul]
  abel

theorem square_Q (a : ℝ) (v : X) :
    ‖Q (reactionSquare p (flat a + v))‖ ≤ (2*|a|+productScale p*‖v‖)*‖v‖ := by
  rw [h.square_split,Q_add,Q_add,Q_flat,zero_add,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_Q_le _).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  · exact (norm_Q_le _).trans (mulX_bound p h.hh h.length _ _)

theorem square_mean (a : ℝ) (hz : w 0 = 0) :
    reactionSquare p (flat a + w) 0 = a^2 + ‖lower p 0 w‖^2 := by
  rw [h.square_split,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,hz,mul_zero,add_zero,average_sq p h.hh h.length]
  simp

theorem force_at (H : E) (hx : extendedRhs p n e t y₂ H)
    (hχ : Cutoff p.χ) (hd : 0 < p.d) (hu : ‖y₂.fst‖ ≤ p.d) (hz : ‖y₂.snd‖ ≤ p.d) :
    H.fst = P n (reactionSquare p y₂.fst - (flat (clock p e t) + y₂.snd) -
      (2:ℝ) • reactionSquare p (flat (clock p e t) + y₂.snd)) := by
  rw [hx.eq,cutForce_fst,h.compose_fast,cutPoint,pt_fst,pt_snd,
    cut_inside p hχ hd hu,cut_inside p hχ hd hz]

end QuadCase

theorem Q_reconstruct (v : X) : flat (v 0) + Q v = v := by rw [Q,P_one,add_sub_cancel]
theorem Q_vanish (v : X) : Q v 0 = 0 := by simp [Q_apply]

def QuadLoad (p : Data) (n : ℕ) (a : ℝ) (v w : X) :=
  P n (reactionSquare p v - (flat a + w) - (2:ℝ) • reactionSquare p (flat a + w))

theorem QuadCase.load_mean (h : QuadCase p) (n : ℕ) (v : X) (a : ℝ) (hw : w 0 = 0) :
    QuadLoad p n a v w 0 =
      (v 0)^2+‖lower p 0 (Q v)‖^2 - a - 2*(a^2+‖lower p 0 w‖^2) := by
  have ht := h.square_mean (v 0) (Q_vanish v)
  rw [Q_reconstruct] at ht
  rw [QuadLoad,P_apply,ite_eq_left (show keeps n 0 by unfold keeps pde; omega),
    lp.coeFn_sub,lp.coeFn_sub,Pi.sub_apply,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ht,h.square_mean _ hw,hw]
  simp

end FoldManifolds

