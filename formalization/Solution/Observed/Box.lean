module
public import Solution.Observed.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One admissible wave input for each comparison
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

namespace LevelTest
variable (g : LevelTest p l b C M N D₀ H L B e σ j U η ε u T A)
include g

theorem observed_realize (h : ObservedFamily p S a r s e) (hm : ObservedLevel p S e α a r s u)
    (he : S.A e (past p e) = A (past p e)) (hr : ε ≤ r) (hs : s ≤ U)
    (d₀ : CubicForces p l K b C M D₀ H) (hd : RootStability p δ N)
    (hg : ∀ n, WaveLaunch p n l K b C M e (past p e) T δ A (S.crit n))
    (hu : U = sizeCap σ j) (hR : ε ≤ R) (hc : Widths c₀)
    (hh : ∀ i, Neighbors i j → Real.exp (-σ*(i:ℝ)^2) ≤ c₀ i)
    (hθ : ε+(turnLoss U η+3*(4*e^9)) < θ) (hn : n ∈ Ioo 0 (J p e)) :
    ∃ w ∈ boxInputs p R c₀ e, turns (columns n ((hitFamily S).m e n) w α)
      (columns pde ((hitFamily S).m e pde) w α) θ := by
  obtain ⟨i,Y,q⟩ := (hg pde).witness d₀ hd g.toTestRange (Or.inl rfl)
    (show u ∈ Icc (past p e) T from ⟨(hg pde).start.2.trans g.reference.1.le,g.reference.2⟩) g.long
  have hw := g.entry_bound q
  have hw' := hw.trans (g.short_input.le.trans hr)
  obtain ⟨v,t,hv,hv₀,ht,ht'⟩ := hm.sample pde _ hw'
  obtain ⟨w,t',hv',_,_,ht''⟩ := hm.sample n _ hw'
  obtain ⟨_,hg'⟩ := h.graph
  exact ⟨_,g.in_target q hu hR hc hh,g.observed_separates q (hg n) (h.start pde) (h.start n) he hn hg' hv hv'
    (g.clock_change hs hw ht') ht hv₀ (g.clock_change hs hw ht'') hθ⟩

end LevelTest


end FoldManifolds

