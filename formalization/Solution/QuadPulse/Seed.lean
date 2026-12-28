module
public import Solution.QuadPulse.Equations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The initial terms and uniform estimates of the slow variation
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

namespace QuadLaunch
variable (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c)
include g

theorem seed (v : W) :
    rootCol p n e φ κ₀ (past p e) c v =
      pt (entryColumn p n κ₀ c v) (ext (clip n v)) :=
  (RootStability.free_start g.force g.launch g.branch (φ (past p e)) g.label v).trans
    (pairLift_derivative g.branch g.label v)

theorem fast_seed (v : W) : quadFast p n e φ κ₀ c v (past p e) = entryColumn p n κ₀ c v := by
  rw [quadFast,g.seed,pt_fst]

theorem slow_seed (v : W) : quadSlow p n e φ κ₀ c v (past p e) = ext (clip n v) := by
  rw [quadSlow,g.seed,pt_snd]

theorem slow_bound (v : W) (hi : i ∈ Icc (-p.h) p.h) (ht : t ∈ Icc (past p e) u) :
    ‖lower p i (quadSlow p n e φ κ₀ c v t)‖ ≤ 2*‖lower p i (ext v)‖ := by
  have hd := ((g.slow_eq v).approx g.slow le_rfl g.stop.2 hi ht).1
  rw [g.slow_seed] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (lower_ext_clip hi.2 _ _) (by norm_num))

theorem slow_strong (v : W) (ht : t ∈ Icc (past p e) u) :
    ‖quadSlow p n e φ κ₀ c v t‖ ≤ 2*‖v‖ := by
  simpa only [lower_self,norm_ext] using g.slow_bound v
    (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩ ht

theorem slow_approx (h₀ : clip n v₀ = v₀) (hi : i ∈ Icc (-p.h) p.h) (ht : t ∈ Icc (past p e) u) :
    ‖lower p i (quadSlow p n e φ κ₀ c v₀ t) -
      fieldHeat (slowRate p e) (t-past p e) (lower p i (ext v₀))‖ ≤
      2*(feedbackLip p a*(u-past p e))*‖lower p i (ext v₀)‖ := by
  have hd := ((g.slow_eq v₀).approx g.slow le_rfl g.stop.2 hi ht).2
  rwa [g.slow_seed,h₀] at hd

theorem full_bound (v : W) (ht : t ∈ stepInterval p e) :
    ‖rootCol p n e φ κ₀ t c v‖ ≤ freeCost p d₀ b C e*‖v‖ :=
  g.root.free_norm g.force g.launch g.branch _ g.label v ht

end QuadLaunch

end FoldManifolds

