module
public import Solution.Swing.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform absorption of the terminal transverse error at the full normal width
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


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}
variable {d' : ℝ}
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

def SwingRoom (p : Data) (e u : ℝ) :=
  swingCap p e u*(2*Real.exp ((u-past p e)/100))*bendRemainder p ≤
    e*normalWidth p e u/8 * Real.exp (1/5*(u-past p e))

theorem swing_room (hh : 1/2 < p.h) (hb : 0 < p.b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ u, p.b ≤ e*u → SwingRoom p e u := by
  filter_upwards [positive_exponent_budget (show 0 < 3/20*p.b by positivity)
    (20736*bendRemainder p) 8,self_mem_nhdsWithin] with e he h₀ u hu
  have hp : 0 < e := h₀
  have hg : 3/20*p.b/e ≤ 3/20*(u-past p e) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (((div_le_iff₀' hp).mpr hu).trans
      (by linarith [(past_bounds p hh e).2])) (by norm_num)
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (pow_nonneg hp.le _))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (1/20*(u-past p e))).le
  rw [mul_assoc (e^8),← Real.exp_add,show 3/20*(u-past p e)+1/20*(u-past p e) =
    1/5*(u-past p e) by ring] at h₂
  have hi : Real.exp (1/20*(u-past p e)) = (tiltWeight p e u)^2*Real.exp ((u-past p e)/100) := by
    rw [tiltWeight,← Real.exp_nat_mul,← Real.exp_add]
    unfold A₀
    congr 1
    norm_num
    ring
  rw [hi,show 1/5*(u-past p e) = (u-past p e)/5 by ring] at h₂
  have := tiltWeight_pos p e u
  rw [SwingRoom,swingCap_formula hp,normalWidth]
  field_simp
  linarith only [h₂]

end FoldManifolds
