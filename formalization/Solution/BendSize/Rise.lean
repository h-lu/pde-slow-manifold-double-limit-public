module
public import Solution.BendError.Force
public import Solution.FastGain.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual-order and smoothed bounds for the rapidly decaying input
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

def pulseEnvelope (p : Data) := riseCost p * pulseSize p

theorem bulk_le_pulse (p : Data) : bulkSize p ≤ pulseSize p := by
  unfold pulseSize
  linarith [bulkSize_ge p]

theorem pulse_ge (p : Data) : 6 ≤ pulseSize p := by
  unfold pulseSize
  linarith [bulkSize_ge p]

theorem pulse_envelope (p : Data) : pulseSize p ≤ pulseEnvelope p :=
  le_mul_of_one_le_left (zero_le_one.trans (pulseSize_ge p)) (riseCost_one p)

theorem envelope_ge (p : Data) : 6 ≤ pulseEnvelope p := (pulse_ge p).trans (pulse_envelope p)


namespace FastDirection
variable (g : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀)
include g

theorem slow_strong_late (ht : t ∈ Icc (past p e) u) (hs : past p e+1 ≤ t) :
    ‖roll p p.h (2/5) (past p e) (quadSlow p n e φ κ₀ c v₀) t‖ ≤ 4*grain p e := by
  rw [roll_norm le_rfl,lower_self]
  exact g.slow_late (by linarith [g.quick]) g.weight (zero_le_one.trans g.quick) ht hs

theorem fast_strong_late (ht : t ∈ Icc (past p e+1+riseLength p) u) :
    ‖roll p p.h (2/5) (past p e) (quadFast p n e φ κ₀ c v₀) t‖ ≤
      pulseEnvelope p*grain p e := by
  rw [pulseEnvelope,mul_assoc]
  have hi : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [g.quad.hh],le_rfl⟩
  have hs : past p e ≤ past p e+1 := le_add_of_nonneg_right zero_le_one
  have hp := zero_lt_one.trans_le (pulseSize_ge p)
  have hg := grain_pos p e
  refine (g.fast_eq v₀).smoothing g.orbit.box (by norm_num) hs (by positivity) (fun _ hr =>
    g.weak_fast (by linarith [g.quick]) (Icc_subset_Icc_left hs hr)) ?_ ht
  intro r hr
  have hr' := Icc_subset_Icc_left hs hr
  refine (g.cross_roll hi _ _ hr').trans ?_
  linarith only [g.slow_strong_late hr' hr.1,mul_le_mul_of_nonneg_right (pulse_ge p) hg.le]

end FastDirection

end FoldManifolds

