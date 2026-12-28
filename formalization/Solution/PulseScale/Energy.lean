module
public import Solution.PulseScale.Drive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A packet fits even when the limiting scaled rank equals the entrance age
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

def RankBand (p : Data) (δ η e : ℝ) (n : ℕ) :=
  0 < n ∧ δ*FoldManifolds.M p e ≤ Real.log (n:ℝ) ∧
    (2*p.h+2)*Real.log (n:ℝ) ≤ (p.b+η)*FoldManifolds.M p e

theorem RankBand.upper (h : RankBand p δ η e n) :
    bandPower p n ≤ expM p e (p.b+η) := by
  rw [bandPower,Real.rpow_def_of_pos (Nat.cast_pos.mpr h.1),expM,Real.exp_le_exp,mul_comm]
  exact h.2.2

theorem energy_margin (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (h₁ : 0 < D₁) (hR : 0 < R) (δ : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ {n : ℕ}, RankBand p δ (D₁/4) e n → ∀ {P : Col},
      leastSize P ≤ expM p e (-(p.b+D₁/2)) → ∀ {v : W}, ‖v‖ ≤ leastSize P*swingPrice p e →
      pulseEnergy p n e (drive p D₃ e) (ext v) ≤ min 1 ((R/2)^2) := by
  have h₀ := (Moderate.pulse hB hπ).mul (Moderate.swing hh hB)
  filter_upwards [h₀.drive_margin hπ hB hD (show 0 < D₁/4 by positivity)
    (show 0 < min 1 ((R/2)^2) by positivity),self_mem_nhdsWithin] with e he ht n hn P hp v hv
  have h₃ := swingPrice_pos p ht
  have h₄ := pulsePrice_nn p e
  rw [pulseEnergy,norm_ext,div_le_iff₀ (drive_pos hB hD.1 ht)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn.upper h₄)
    (hv.trans (mul_le_mul_of_nonneg_right hp h₃.le)) (norm_nonneg _)
    (mul_nonneg h₄ (expM_pos _ _ _).le)).trans ?_
  rw [show -(D₁/4) = p.b+D₁/4 + -(p.b+D₁/2) by ring,← expM_mul] at he
  linarith only [he]

end FoldManifolds

