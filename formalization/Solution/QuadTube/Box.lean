module
public import Solution.QuadTube.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds for all sources inside the open margins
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

namespace QuadSpace
variable (h : QuadSpace p R A)
include h

theorem loaded_Q (n : ℕ) (ha : |a| ≤ 2*p.b) (hm : |v 0| ≤ A) (hv : ‖Q v‖ ≤ 12*R)
    (hw : ‖w‖ ≤ 2*R) : ‖Q (QuadLoad p n a v w)‖ ≤ 6*R := by
  have hp := productScale_nonneg p
  have hq := h.toQuadCase.square_Q (v 0) (Q v)
  rw [Q_reconstruct] at hq
  have hv' : ‖Q (reactionSquare p v)‖ ≤ R := by
    refine hq.trans ((mul_le_mul (show 2*|v 0|+productScale p*‖Q v‖ ≤ 1/12 by
      linarith only [h.smallA,h.slope,hm,mul_le_mul_of_nonneg_left hv hp,
        mul_nonneg hp h.posR.le]) hv (norm_nonneg _) (by norm_num)).trans_eq ?_)
    ring
  have hw' : ‖Q (reactionSquare p (flat a + w))‖ ≤ R := by
    refine (h.toQuadCase.square_Q a w).trans
      ((mul_le_mul (show 2*|a|+productScale p*‖w‖ ≤ 1/2 by
        linarith only [h.toQuadCase.depth,h.slope,ha,mul_le_mul_of_nonneg_left hw hp,
          mul_nonneg hp h.posR.le]) hw (norm_nonneg _) (by norm_num)).trans_eq ?_)
    ring
  rw [QuadLoad,Q_retained,Q_sub,Q_sub,Q_add,Q_flat,zero_add,Q_smul]
  refine (norm_P_le _ _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  linarith [norm_Q_le w,h.posR]

theorem loaded_mean (n : ℕ) (ha : |a| ≤ 2*p.b) (hm : |v 0| ≤ A) (hv : ‖Q v‖ ≤ 12*R)
    (hw : ‖w‖ ≤ 2*R) (hz : w 0 = 0) : |QuadLoad p n a v w 0| ≤ 1 := by
  have hh : 0 ≤ p.h := by linarith [h.hh]
  have hl : ∀ x : X, ‖x‖ ≤ 1/10 → ‖lower p 0 x‖^2 ≤ 1/100 := fun x hx => by
    nlinarith only [norm_nonneg (lower p 0 x),(norm_lower_le p hh x).trans hx]
  have hb := hl w (by linarith [h.radius])
  have hc := hl (Q v) (by linarith [h.radius])
  have hd := abs_le.mp (ha.trans (show 2*p.b ≤ 1/10 by linarith [h.toQuadCase.depth]))
  have he := abs_le.mp (hm.trans (show A ≤ 1/10 by linarith [h.smallA]))
  rw [h.toQuadCase.load_mean n _ a hz,abs_le]
  constructor <;> nlinarith [hd.1,hd.2,he.1,he.2,sq_nonneg (‖lower p 0 (Q v)‖),
    sq_nonneg (‖lower p 0 w‖)]

theorem upward (n : ℕ) (ha : -2*p.b ≤ a) (hb : a ≤ p.b+e) (hm : v 0 = -A)
    (hw : ‖w‖ ≤ 2*R) (hz : w 0 = 0)
    (he : p.b+e+2*(p.b+e)^2+8*R^2 < A^2) :
    0 < QuadLoad p n a v w 0 := by
  have hs : a+2*a^2 ≤ p.b+e+2*(p.b+e)^2 := by
    have hp : 0 ≤ 1+2*(a+(p.b+e)) := by linarith [h.toQuadCase.depth]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hp]
  have ht := (norm_lower_le p (show 0 ≤ p.h by linarith [h.hh]) w).trans hw
  rw [h.toQuadCase.load_mean n _ a hz,hm]
  nlinarith only [hs,he,sq_nonneg (‖lower p 0 (Q v)‖),
    pow_le_pow_left₀ (norm_nonneg _) ht 2]

end QuadSpace

end FoldManifolds
