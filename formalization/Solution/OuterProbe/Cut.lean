module
public import Solution.OuterProbe.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The intermediate cut at the first slow rate reaching the fixed constant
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

structure MiddleCut (p : Data) (e : ℝ) (m : ℕ) : Prop where
  index : 2 ≤ m
  sub : m ≤ J p e
  fast : 48 ≤ μ p m
  upper : ∀ j < m, e*μ p j ≤ A₀
  lower : A₀ ≤ e*μ p m

theorem middle_cut (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ m, MiddleCut p e m := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3000)] with e he
  have h₀ := he.1
  have h₁ : 1 ≤ e*(J p e : ℝ) := by
    have h₁ := (div_le_iff₀' h₀).mp ((Real.add_one_le_exp (p.B/e) |>.trans (J_lower p e)) |>
      fun h => (le_add_of_nonneg_right zero_le_one).trans h)
    exact hB.trans h₁
  have h₂ : A₀ ≤ e*μ p (J p e) := by
    rw [μ_pi _ hπ]
    refine le_trans (by norm_num [A₀] : A₀ ≤ 1) (h₁.trans (mul_le_mul_of_nonneg_left ?_ h₀.le))
    have h₃ := Nat.one_le_cast (α := ℝ) |>.mpr (J_pos p e)
    nlinarith
  have hex : ∃ j, A₀ ≤ e*μ p j := ⟨_,h₂⟩
  let m := Nat.find hex
  have hm : A₀ ≤ e*μ p m := Nat.find_spec hex
  have hf : 48 ≤ μ p m := by
    apply le_of_mul_le_mul_left _ h₀
    exact le_trans (by unfold A₀; linarith [he.2] : e*48 ≤ A₀) hm
  refine ⟨m,⟨?_,Nat.find_min' hex h₂,hf,fun j hj => le_of_not_ge (Nat.find_min hex hj),hm⟩⟩
  by_contra! h
  have hi := μ_mono p (show m ≤ 1 by omega)
  rw [μ_pi p hπ 1] at hi
  norm_num at hi
  linarith

end FoldManifolds

