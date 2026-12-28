module
public import Solution.SmallerRank.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smaller ranks see identical inputs while the two PDE images separate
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


theorem RotationWitness.smaller (h : RotationWitness p S e n R)
    (hs : ScoreBounds p (hitFamily S)) (he : e ∈ Ioc 0 S.ε₀)
    (hρ : 0 < p.ρ) (hR : R ≤ p.r/4) (hk : 0 < k) (hkn : k ≤ n) (i : Test) :
    min 1 (tiltLower p) ≤ 8*FoldManifolds.Z (hitFamily S) i e k p.ρ R + 12*e := by
  let z := FoldManifolds.Z (hitFamily S) i e k p.ρ R
  have hp := he.1
  have h₀ : 0 ≤ z := Z_nonneg _ _ _ _ _ _
  change min 1 (tiltLower p) ≤ 8*z + 12*e
  by_cases hz : z ≤ 1/2
  · obtain ⟨w₀,w₁,hw₀,hw₁,hc,ht⟩ := h
    have hh : clip k w₁ = clip k w₀ := by
      rw [← clip_nest hk hkn w₁,hc,clip_nest hk hkn]
    have h₁ := hs.terminal (n:=k) he hρ hR hw₀ i
    have h₂ := hs.terminal (n:=k) he hρ hR hw₁ i
    rw [hitDerivative_eq hh] at h₂
    have hi := score_via h₁ h₂ hz
    obtain ⟨hg,hr⟩ := ht pde (Or.inr rfl)
    unfold z at h₀ ⊢
    cases i with
    | gap => exact (min_le_left _ _).trans (by linarith only [hi,hg,hp,h₀])
    | relative => exact (min_le_right _ _).trans (by linarith only [hi,hr])
  exact (min_le_left _ _).trans (by linarith)

end FoldManifolds
