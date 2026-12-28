module
public import Solution.LiftBounds.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One separation margin supplies the estimates for every rank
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

theorem Separated.double (hs : Separated p C e) (hC : 0 < C) (he : 0 < e) :
    Real.exp (C/e) * (Real.exp (C/e) * logLoss p (J p e)) ≤ e^10 := by
  have hp := Real.one_le_exp_iff.mpr (div_pos hC he).le
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide : 2 ≤ 10))
    (logLoss_pos p (J_pos p e)).le).trans ?_
  rw [logLoss,← mul_assoc]
  exact hs

theorem PricedCharts.budget (q : PricedCharts p l K b C M H a T c δ S) (hB : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ R,
      DampedBudget p l b C e (Real.exp (S.C₀/e)) (bandSize S.C₀ e) R := by
  filter_upwards [Ioc_mem_nhdsGT q.small.1,
    starting_cut q.force.length hB q.force.lip_nonneg,
    wide_barrier q.force.length hB (barrierRate p (forceLip p l b C)),
    full_damping q.force.length hB (barrierExponent p (forceLip p l b C)),
    tiny_mul (2*rowSumCost p) q.exponent,room_above q.force.length hB (forceLip p l b C)]
    with e he hcut hm hd ht hr
  obtain ⟨R,hb⟩ := hcut
  have hs := (q.start e he).1
  exact ⟨R,hb,hm,hr,hd,Real.one_le_exp_iff.mpr (div_pos q.exponent he.1).le,
    hs.damped q.exponent he.1 ht,hs.double q.exponent he.1,q.small_loss he⟩

end FoldManifolds

