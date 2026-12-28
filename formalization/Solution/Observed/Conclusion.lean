module
public import Solution.Observed.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent conclusions with the exponent fixed in advance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}
variable {c₀ : ℕ → ℝ}
variable {q : PreparedModel p} {z₀ : Corridor q} {j₀ : PathBounds z₀} {B₀ R₀ : ℝ}

theorem FixedPaths.tangent (h : FixedPaths j₀ B₀ R₀ S) (hB : 1 ≤ B₀)
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ObservedStart (chosen p B₀ R₀) n e
      (S.A e) (S.crit n) (S.m e n))
    (hd : RootStability (chosen p B₀ R₀) δ N) :
    PartC (chosen p B₀ R₀) (hitFamily S) := by
  obtain ⟨r,hr,s,_,hf⟩ := h.observed_levels hb
  refine h.partC (zero_lt_one.trans_le hB) fun R hR _ hc => ?_
  have hu : ForceJets (chosen p B₀ R₀) q.l q.K q.b q.C q.M :=
    (q.domain.exponent B₀).withRadius R₀
  exact observed_turn hu q.reaction hB hd h.passage.selection.1.entrances
    (mul_pos (by norm_num) j₀.age) hr hf hR.1 hc


theorem FixedSelection.tangent (h : FixedSelection q r S) (hB : 1 ≤ p.B)
    (hv : FixedPaths j₀ p.B r (S.narrow E₀)) :
    PartC {p with r := r} (hitFamily (S.narrow E₀)) := by
  have hs : ∃ d R, RootStability {p with r := r} d R := by
    obtain ⟨_,_,_,_,_,_,_,hu,_⟩ := h.charts
    exact hu.stability
  obtain ⟨δ,N,hd⟩ := hs
  exact hv.tangent hB (h.observed hB E₀) hd

end FoldManifolds

