module
public import Solution.BendSize.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two observation orders needed for a quadratic source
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

def BendOrder (p : Data) (e i t : ℝ) :=
  i = -p.h ∨ (i = p.h ∧ past p e+1+riseLength p ≤ t)

theorem BendOrder.mem (h : BendOrder p e i t) (hh : 1/2 < p.h) : i ∈ Icc (-p.h) p.h := by
  rcases h with rfl | ⟨rfl,_⟩ <;> constructor <;> linarith


namespace FastDirection
variable (g : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀)
include g

theorem fast_size (hi : BendOrder p e i t) (ht : t ∈ Icc (past p e) u) :
    ‖roll p i (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) t‖ ≤
      pulseEnvelope p*grain p e := by
  rcases hi with rfl|⟨rfl,hs⟩
  · exact (g.weak_fast (by linarith [g.quick]) ht).trans
      (mul_le_mul_of_nonneg_right (pulse_envelope p) (grain_pos _ _).le)
  exact g.fast_strong_late ⟨hs,ht.2⟩

theorem slow_size (hi : BendOrder p e i t) (ht : t ∈ Icc (past p e) u) :
    ‖roll p i (2/5) (past p e) (quadSlow p n e φ κ₀ c v₀) t‖ ≤
      pulseEnvelope p*grain p e := by
  have hh := (hi.mem g.quad.hh).2
  rcases hi with rfl|⟨rfl,hs⟩
  · exact ((roll_mono hh (by linarith [g.quick] : 2/5 ≤ bulkRate p e) ht.1 _).trans
      (g.weak_slow ht)).trans (mul_le_mul_of_nonneg_right
        ((bulk_le_pulse p).trans (pulse_envelope p)) (grain_pos _ _).le)
  refine (g.slow_strong_late ht (by linarith [Nat.cast_nonneg (α := ℝ) (riseLength p)])).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [envelope_ge p]) (grain_pos _ _).le

end FastDirection

end FoldManifolds

