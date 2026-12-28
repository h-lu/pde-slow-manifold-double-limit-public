module
public import Solution.TurnWitness.Uniform
public import Solution.Threshold.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed flat coefficient costs an arbitrarily small part of the age excess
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

theorem Moderate.drive_margin (h : Moderate p U) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (hσ : 0 < σ) (hK : 0 < K) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), U e*expM p e (-σ) ≤ K*drive p D₃ e := by
  have hb := zero_lt_one.trans_le hB
  have hh := (Moderate.const hB (K*D₃)⁻¹).mul h
  filter_upwards [hh.to_pow hπ hB (half_pos hσ) 1,self_mem_nhdsWithin,
    (J_div_M hπ hb).eventually (ge_mem_nhds (half_pos hσ)),
    (M_tendsto hπ hb).eventually (eventually_gt_atTop 0)] with e he he' hj hm
  have hp : 0 < e := he'
  rw [pow_one,mul_assoc,inv_mul_le_iff₀ (mul_pos hK hD.1)] at he
  have hx : expM p e (-(σ/2)) ≤ Real.exp (-(J p e:ℝ)) := by
    rw [expM,Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    exact (div_le_iff₀ hm).mp hj
  have hd := (flatCoefficient_bounds p hb hp hD).1
  rw [show -σ = -(σ/2) + -(σ/2) by ring,← expM_mul,← mul_assoc]
  refine (mul_le_mul he hx (expM_pos _ _ _).le (mul_nonneg (mul_pos hK hD.1).le hp.le)).trans ?_
  unfold drive
  linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hK hp).le]

end FoldManifolds

