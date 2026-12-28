module
public import Solution.QuadPulse.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform interior control for the centered trajectory and its variations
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

structure QuadTrack (p : Data) (d₀ n : ℕ) (K b C M δ N e a u R A : ℝ) (φ : ℝ → ℝ)
    (κ₀ : Critical) (c : W) : Prop extends QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c where
  orbit : QuadOrbit p e R A u (rootPath p n e φ κ₀ c)
  radius : ‖c‖ ≤ R
  finite : low p e c = c
  rank : J p e ≤ n

theorem ColumnData.tracked (g : ColumnData p d₀ K b C M δ N e φ)
    (h : QuadStep p e R A) (hφ : |φ (past p e)| + 3*R - past p e < A)
    (hb : SlowBox p e a) (hn : J p e ≤ n) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ ≤ R) (hr : ‖c‖ < 2*p.r) (hl : low p e c = c)
    (hu : u ∈ stepInterval p e)
    (hs : ∀ t ∈ Icc 0 u, aMean (rootPath p n e φ κ₀ c t) ≤ p.ρ) :
    QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c := by
  have ho := (g.start hg ⟨clip_low hn hl,hr⟩ hl).quad_orbit h hφ g.root.toRootDomain hb hc hu hs
  exact ⟨⟨g,h.toQuadCase,hb,hg,hr,hu,fun _ ht =>
    ⟨(ho.size ht).1.trans_lt h.height_gap,(ho.size ht).2.trans_lt h.margin⟩⟩,ho,hc,hl,hn⟩

namespace QuadTrack
variable (g : QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c)
include g

theorem kept : clip n c = c := clip_low g.rank g.finite

theorem loss : entryLoss p * ‖c‖ ≤ 1 :=
  (mul_le_mul_of_nonneg_left g.radius g.quad.loss_nn).trans g.orbit.step.loss

theorem entry (hi : i ∈ Icc (-p.h) p.h) (v : W) :
    ‖lower p i (quadFast p n e φ κ₀ c v (past p e))‖ ≤ 3*‖lower p i (ext v)‖ := by
  rw [g.fast_seed]
  exact g.quad.entry_bound g.root.toRootDomain g.branch g.label hi v g.loss

theorem cross_bound (hi : i ∈ Icc (-p.h) p.h) (z : ℝ → X) (ht : t ∈ Icc (past p e) u) :
    ‖lower p i (crossLoad p n e (rootPath p n e φ κ₀ c) z t)‖ ≤
      3/2 * ‖lower p i (z t)‖ :=
  (fastProduct_separate g.quad.hh g.quad.length hi _ _).trans
    (mul_le_mul_of_nonneg_right (g.orbit.slow_size ht) (norm_nonneg _))

theorem cross_roll (hi : i ∈ Icc (-p.h) p.h) (β : ℝ) (z : ℝ → X)
    (ht : t ∈ Icc (past p e) u) :
    ‖roll p i β (past p e) (crossLoad p n e (rootPath p n e φ κ₀ c) z) t‖ ≤
      3/2 * ‖roll p i β (past p e) z t‖ := by
  rw [roll_norm hi.2,roll_norm hi.2,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.cross_bound hi _ ht) (Real.exp_pos _).le

end QuadTrack

end FoldManifolds

