module
public import Solution.Observed.Evidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opposite low-rank and PDE tests at the observed level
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

namespace LevelTest
variable (g : LevelTest p l b C M N D₀ H L B e σ j U η ε u T A)
include g

variable (q : WitnessPulse p pde l K b C M e (past p e) T δ N D₀ H A k i j Y L B u)
include q

theorem observed_pde_covers (hs : ObservedStart p pde e φ k f) (he : φ (past p e) = A (past p e))
    (hg : EntryGraph p pde e D₁ k f)
    (hw : SampleAt p pde e f (entryWave p e A k i (turnSize p e (past p e) u j)) v t P)
    (ht : |t-u| ≤ U^8*turnSize p e (past p e) u j) (ht' : 1 ≤ t) (hv : Cooled p pde e (par t v)) :
    CoversRow P (beat i j) (turnLoss U η+3*(4*e^9)) := by
  have hx : par t v ∈ strip (horizon p e) (2*p.r) :=
    ⟨Ioo_subset_Icc_self hw.time,hw.point.2⟩
  have ha := q.small.1
  rw [hw.column]
  exact (hs.compare _ hx ht' hv).covers (g.observed_base_covers q hs he hg hw ht) g.loss (by positivity)

theorem observed_finite_excludes (d₀ : WaveLaunch p n l K b C M e (past p e) T δ A k')
    (hs : ObservedStart p n e φ k' f) (he : φ (past p e) = A (past p e))
    (hn : n ∈ Ioo 0 (J p e))
    (hw : SampleAt p n e f (entryWave p e A k i (turnSize p e (past p e) u j)) v t P)
    (ht : |t-u| ≤ U^8*turnSize p e (past p e) u j) :
    NormalRow P (beat i j) ε := by
  have hh : n ∈ Ioc 0 j := ⟨hn.1,by have := hn.2; have := g.last_row; omega⟩
  rw [hw.column]
  exact g.finite_normal d₀ q.stable (g.observe ht g.later).time hh hw.point
    (hs.finite_plane d₀ he hn.1 hn.2.le hw.time hw.point)
    (g.finite_small hw.size (g.entry_bound q)) ht _

theorem observed_separates (d₀ : WaveLaunch p n l K b C M e (past p e) T δ A k')
    (hs : ObservedStart p pde e φ k f) (hs' : ObservedStart p n e φ k' f')
    (he : φ (past p e) = A (past p e)) (hn : n ∈ Ioo 0 (J p e))
    (hg : EntryGraph p pde e D₁ k f)
    (hw : SampleAt p pde e f (entryWave p e A k i (turnSize p e (past p e) u j)) v t P)
    (hw' : SampleAt p n e f' (entryWave p e A k i (turnSize p e (past p e) u j)) w s Q)
    (ht : |t-u| ≤ U^8*turnSize p e (past p e) u j) (ht' : 1 ≤ t) (hv : Cooled p pde e (par t v))
    (ht'' : |s-u| ≤ U^8*turnSize p e (past p e) u j)
    (hθ : ε+(turnLoss U η+3*(4*e^9)) < θ) : turns Q P θ :=
  (g.observed_finite_excludes q d₀ hs' he hn hw' ht'').turns (g.small_pos.le.trans g.short.le)
    hw'.split hw.split (g.observed_pde_covers q hs he hg hw ht ht' hv) hθ

end LevelTest


end FoldManifolds
