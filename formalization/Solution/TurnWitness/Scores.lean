module
public import Solution.TurnTime.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Both tests at the physical scale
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
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

def tiltLower (p : Data) := (1/2)/(4*bendRatioBound p)

theorem QuadCase.lower_pos (h : QuadCase p) : 0 < tiltLower p := by
  have := zero_lt_one.trans_le h.ratio_large
  unfold tiltLower
  positivity

def TurnScores (p : Data) (e : ℝ) (P Q : Col) :=
  1-7*e ≤ score P Q .gap ∧ tiltLower p ≤ 2*score P Q .relative+12*e

theorem Rotates.transfer (h : Rotates p e t P Q) (he : e ∈ Ioc 0 (1/6))
    (hp : Split P') (hq : Split Q') (hp' : Beside e P' P) (hq' : Beside e Q' Q) :
    TurnScores p e P' Q' := by
  obtain ⟨_,_,_,hd,hs⟩ := h
  obtain ⟨h₁,h₂⟩ := hs.tests hd (hq'.split_base hq (by linarith [he.2])) (by linarith [he.2])
  have h₃ := hp'.gap_transfer hq' hp hq ⟨he.1.le,by linarith [he.2]⟩
  exact ⟨by linarith only [h₁,h₃],
    h₂.trans (hp'.relative_transfer hq' hp hq (Ioc_subset_Icc_self he))⟩

/-- The paired inputs retain the same coordinates up to rank n.  Keeping the
second test against the undisturbed PDE also handles all smaller ranks. -/
def RotationWitness (p : Data) (S : Family) (e : ℝ) (n : ℕ) (R : ℝ) :=
  ∃ w₀ w₁ : W, ‖w₀‖ ≤ R ∧ ‖w₁‖ ≤ R ∧ clip n w₁ = clip n w₀ ∧
    ∀ m, m = n ∨ m = pde → TurnScores p e (hitDerivative S e m w₀ p.ρ)
      (hitDerivative S e pde w₁ p.ρ)

end FoldManifolds

