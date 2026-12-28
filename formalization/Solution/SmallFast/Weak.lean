module
public import Solution.SmallRoll.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted first fast variation in the dual order
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


def pulseSize (p : Data) := 400*bulkSize p

theorem pulseSize_ge (p : Data) : 1 ≤ pulseSize p := by
  unfold pulseSize
  linarith [bulkSize_ge p]

namespace Falling
variable (g : Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem weak_fast (hb : 2/5 ≤ bulkRate p e) (ht : t ∈ Icc (past p e) u) :
    ‖roll p (-p.h) (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) t‖ ≤
      pulseSize p * grain p e := by
  have hi : -p.h ∈ Icc (-p.h) p.h := ⟨le_rfl,by linarith [g.quad.hh]⟩
  have hg := grain_pos p e
  have hB := zero_lt_two.trans_le (bulkSize_ge p)
  have hd := (g.fast_eq v₀).damped g.orbit.box hi (b := 2/5) ⟨by norm_num,by norm_num⟩
    (show 0 ≤ 3/2*(bulkSize p*grain p e) by positivity) (fun r hr =>
      (g.cross_roll hi _ _ hr).trans (mul_le_mul_of_nonneg_left
        ((roll_mono hi.2 hb hr.1 _).trans (g.weak_slow hr)) (by norm_num))) ht
  rw [lower_Q hi.2] at hd
  have ha := (norm_Q_le _).trans (g.entry hi v₀)
  unfold pulseSize
  linarith only [hd,ha,g.end_fast hb,g.weak_label,
    mul_le_mul_of_nonneg_right (bulkSize_ge p) hg.le,hg]

theorem slow_short (hβ : β ≤ bulkRate p e) (ht : t ∈ Icc (past p e) u) :
    ‖quadSlow p n e φ κ₀ c v₀ t‖ ≤ 4*Real.exp (-β*(t-past p e)) := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
  refine le_trans ?_ (g.strong_slow ht)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr ht.1))) (norm_nonneg _)

end Falling

end FoldManifolds

