module
public import Solution.SmallRoll.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay of the slow variation of a near-minimal column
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


structure Falling (p : Data) (d₀ n : ℕ) (K b C M δ N e a u R A : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (c v₀ : W) : Prop extends
    QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c where
  upper : ‖v₀‖ ≤ 1
  fixed : low p e v₀ = v₀
  square : grain p e/4 ≤ ‖lower p 0 (ext v₀)‖^2
  endSize : Real.exp (bulkRate p e*(u-past p e))*‖rootCol p n e φ κ₀ u c v₀‖ ≤ grain p e

theorem NearUnit.falling (h : NearUnit p n e E₀ φ κ₀ u c P₁ v₄)
    (g : QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c)
    (he : Real.exp (bulkRate p e*(u-past p e))*(unitPrice e E₀ * leastSize P₁) ≤ grain p e) :
    Falling p d₀ n K b C M δ N e a u R A φ κ₀ c (unitLabel p e v₄) :=
  ⟨g,h.extent.2,unitLabel_fixed _ _ _,h.square (by linarith [g.quad.hh]),
    (mul_le_mul_of_nonneg_left h.residual (Real.exp_pos _).le).trans he⟩

namespace Falling
variable (g : Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem kept_dir : clip n v₀ = v₀ := clip_low g.rank g.fixed

theorem mixed (hi : i ∈ Icc (-p.h) p.h) (ht : t ∈ Icc (past p e) u) :
    ‖roll p i (bulkRate p e) (past p e) (quadSlow p n e φ κ₀ c v₀) t‖ ≤
      2*(grain p e+‖selectRows (fun j => ¬backRows p e j) (lower p i (ext v₀))‖) := by
  have h₀ := (g.slow_eq v₀).mixed_roll g.slow le_rfl g.stop.2 hi ht
  rw [g.slow_seed,g.kept_dir] at h₀
  refine h₀.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) zero_le_two)
  exact (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (rootCol p n e φ κ₀ u c v₀))
    (Real.exp_pos _).le).trans g.endSize

theorem strong_slow (ht : t ∈ Icc (past p e) u) :
    Real.exp (bulkRate p e*(t-past p e))*‖quadSlow p n e φ κ₀ c v₀ t‖ ≤ 4 := by
  have hh : 0 ≤ p.h := by linarith [g.quad.hh]
  have hi := g.mixed (i := p.h) ⟨by linarith,le_rfl⟩ ht
  rw [roll_norm le_rfl,lower_self,lower_self] at hi
  linarith only [hi,grain_le hh e,(selectRows_norm (fun j => ¬backRows p e j) (ext v₀)).trans
    ((norm_ext v₀).le.trans g.upper)]

theorem weak_slow (ht : t ∈ Icc (past p e) u) :
    ‖roll p (-p.h) (bulkRate p e) (past p e) (quadSlow p n e φ κ₀ c v₀) t‖ ≤
      bulkSize p * grain p e := by
  have hh : 0 ≤ p.h := by linarith [g.quad.hh]
  refine (g.mixed ⟨le_rfl,by linarith⟩ ht).trans ?_
  have hp := grain_pos p e
  have hl := (back_tail hh g.quad.hπ g.slow.he.1 (ext v₀)).trans
    (mul_le_of_le_one_right (by positivity) ((norm_ext v₀).le.trans g.upper))
  unfold bulkSize
  linarith only [hl]

end Falling

end FoldManifolds

