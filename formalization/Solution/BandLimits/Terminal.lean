module
public import Solution.BandLimits.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a single pulse to the worst discrepancy on the physical ball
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


theorem ScoreBounds.terminal (h : ScoreBounds p (hitFamily S)) (he : e ∈ Ioc 0 S.ε₀)
    (hρ : 0 < p.ρ) (hR : R ≤ p.r/4) (hw : ‖w₀‖ ≤ R) (i : Test) :
    score (hitDerivative S e n w₀ p.ρ) (hitDerivative S e pde w₀ p.ρ) i ≤
      FoldManifolds.Z (hitFamily S) i e n p.ρ R :=
  h.le_worst he (right_mem_Icc.mpr hρ.le) (closedBall_subset_closedBall hR)
    (mem_closedBall_zero_iff.mpr hw)

theorem RotationWitness.terminal (h : RotationWitness p S e n R) (hs : ScoreBounds p (hitFamily S))
    (he : e ∈ Ioc 0 S.ε₀) (hρ : 0 < p.ρ) (hR : R ≤ p.r/4) :
    1-7*e ≤ FoldManifolds.Z (hitFamily S) .gap e n p.ρ R ∧
    tiltLower p ≤ 2*FoldManifolds.Z (hitFamily S) .relative e n p.ρ R+12*e := by
  obtain ⟨w₀,w₁,_,hw,hc,ht⟩ := h
  have hi := ht n (Or.inl rfl)
  rw [← hitDerivative_eq hc S e p.ρ] at hi
  exact ⟨hi.1.trans (hs.terminal he hρ hR hw _),hi.2.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hs.terminal he hρ hR hw _) zero_le_two) _)⟩

end FoldManifolds
