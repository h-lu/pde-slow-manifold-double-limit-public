module
public import Solution.SmallVector.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The retained part keeps a fixed fraction of the input norm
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


def unitLabel (p : Data) (e : ℝ) (v : D) := low p e v.snd

structure NearUnit (p : Data) (n : ℕ) (e E₀ : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical)
    (t : ℝ) (c : W) (P₁ : Col) (v : D) : Prop where
  split : Split P₁
  basis : HeatBasis p n e E₀ φ κ₀ t c P₁
  norm : ‖v‖ = 1
  image : ‖P₁ v‖ ≤ 2*leastSize P₁
  small : unitPrice e E₀ * leastSize P₁ ≤ 1/2

theorem HeatBasis.near_unit (h : HeatBasis p n e E₀ φ κ₀ t c P₁) (hP : Split P₁)
    (hs : unitPrice e E₀ * leastSize P₁ ≤ 1/2) :
    ∃ v, NearUnit p n e E₀ φ κ₀ t c P₁ v := by
  obtain ⟨v,hv,hv'⟩ := hP.near_unit
  exact ⟨v,hP,h,hv,hv',hs⟩

namespace NearUnit
variable (h : NearUnit p n e E₀ φ κ₀ t c P₁ v₄)
include h

theorem extent : ‖unitLabel p e v₄‖ ∈ Icc (1/2:ℝ) 1 := by
  refine ⟨?_,(norm_clip_le _ _).trans ((WithLp.norm_snd_le _ v₄).trans_eq h.norm)⟩
  have h₁ := (h.basis.unit_width h.image).trans h.small
  unfold widthSum at h₁
  have h₂ : 1 ≤ |v₄.fst| + ‖v₄.snd‖ := h.norm.symm.trans_le (norm_par_le _ _)
  unfold unitLabel
  linarith only [h₁,h₂,norm_le_norm_sub_add v₄.snd (low p e v₄.snd),
    norm_nonneg (rootCol p n e φ κ₀ t c (low p e v₄.snd))]

theorem residual : ‖rootCol p n e φ κ₀ t c (unitLabel p e v₄)‖ ≤
    unitPrice e E₀ * leastSize P₁ := by
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (h.basis.unit_width h.image))

end NearUnit

theorem unitLabel_fixed (p : Data) (e : ℝ) (v : D) :
    low p e (unitLabel p e v) = unitLabel p e v := clip_idem _ _

end FoldManifolds

