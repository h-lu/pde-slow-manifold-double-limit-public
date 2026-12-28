module
public import Solution.QuadSign.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An outward variation concentrated above the intermediate spectral cutoff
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

structure Outward (p : Data) (e R : ℝ) (m : ℕ) (c v : W) : Prop where
  low : FoldManifolds.low p e v = v
  high : P m (ext v) = 0
  weak : ‖lower p (-p.h) (ext v)‖ ≤ R
  pairing : R^2/2 ≤ inner ℝ (ext c) (lower p (-p.h) (ext v))
  outward : 0 < inner ℝ c v

structure SurfaceTest (p : Data) (d₀ n m : ℕ) (K b C M δ N e a u R A : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W) : Prop extends
    QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c where
  direction : Outward p e R m c v
  small : entryLoss p*R ≤ 1/24
  high : 48 ≤ μ p m
  rate : 1/100 ≤ e*μ p m
  feedback : Real.exp (1/100*(u-past p e))*(2*(feedbackLip p a*(u-past p e))) ≤ 1

namespace SurfaceTest
variable (g : SurfaceTest p d₀ n m K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem retain : clip n v₀ = v₀ := clip_low g.rank g.direction.low

theorem weak_order : -p.h ∈ Icc (-p.h) p.h := ⟨le_rfl,by linarith [g.quad.hh]⟩

theorem slow_damp (ht : t ∈ Icc (past p e) u) :
    ‖roll p (-p.h) (1/100) (past p e) (quadSlow p n e φ κ₀ c v₀) t‖ ≤ 2*R :=
  (g.high_damp g.retain g.weak_order g.direction.high (by norm_num) g.rate g.feedback ht).trans
    (mul_le_mul_of_nonneg_left g.direction.weak (by norm_num))

theorem small_entry :
    ‖lower p (-p.h) (entryColumn p n κ₀ c v₀)‖ ≤ R/12 := by
  have hd := g.quad.entry_high g.root.toRootDomain g.branch g.label g.weak_order v₀
    (b := 1/24) (by norm_num) (m := m) (by linarith [g.high])
  rw [← lower_P p g.weak_order.2,g.direction.high,lower_zero p g.weak_order.2,
    norm_zero,mul_zero,zero_add] at hd
  have hh := (mul_le_mul_of_nonneg_left g.radius g.quad.loss_nn).trans g.small
  exact hd.trans ((mul_le_mul (show 1/24+entryLoss p*‖c‖ ≤ 1/12 by linarith)
    g.direction.weak (norm_nonneg _) (by norm_num)).trans_eq (by ring))

end SurfaceTest

end FoldManifolds

