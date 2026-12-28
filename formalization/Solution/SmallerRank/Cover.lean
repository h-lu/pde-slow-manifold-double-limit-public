module
public import Solution.SmallerRank.Shared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of a covering rank on an exponentially growing scale
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {D₇ D₈ ε₀ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

variable {i : Test} {S' : Family} {C₀ : ℝ}


theorem covering_rank (hπ : p.L = Real.pi) (hB : 0 < p.B) (hh : 1/2 < p.h)
    (hγ : 0 < γ) (hb : (2*p.h+2)*(2*γ) ≤ p.b) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → Real.log (k:ℝ) ≤ γ*FoldManifolds.M p e →
      ∃ n ≥ k, RankBand p γ η e n := by
  filter_upwards [((M_tendsto hπ hB).const_mul_atTop hγ).eventually (eventually_ge_atTop 1)]
    with e he k hk hl
  let x := γ*FoldManifolds.M p e
  let n := ⌈Real.exp x⌉₊
  have h₀ : Real.exp x ≤ n := Nat.le_ceil _
  have hx : 1 ≤ x := he
  have hp : 0 < (n:ℝ) := (Real.exp_pos x).trans_le h₀
  have h₁ : k ≤ n := Nat.cast_le.mp (((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hk)).mp hl).trans h₀)
  have h₂ : Real.log (n:ℝ) ≤ 2*x := by
    apply (Real.log_le_iff_le_exp hp).mpr
    rw [two_mul,Real.exp_add]
    have hn : (n:ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hi : 2 ≤ Real.exp x := by linarith only [hx,Real.add_one_le_exp x]
    nlinarith only [hi,hn]
  refine ⟨n,h₁,hk.trans_le h₁,(Real.le_log_iff_exp_le hp).mpr h₀,?_⟩
  refine (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*p.h+2 by linarith)).trans ?_
  unfold x
  rw [← mul_assoc 2 γ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb.trans (le_add_of_nonneg_right hη.le)) (μ_nonneg _ _)

end FoldManifolds
