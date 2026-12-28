module
public import Solution.Lower.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Placing the turning input in the prescribed physical coefficient box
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

theorem clock_change (hs : s ≤ U) (hw : ‖w‖ ≤ U*turnSize p e (past p e) u j)
    (ht : e*|t-u| ≤ s*‖w‖) :
    |t-u| ≤ U^8*turnSize p e (past p e) u j := by
  have hu := g.budget.pos
  have he := g.rate.1
  have ha := turnSize_pos p e (past p e) u j
  have hi := ht.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hh := (le_inv_mul_iff₀ he).mpr (hi.trans (mul_le_mul_of_nonneg_left hw hu.le))
  refine hh.trans ((mul_le_mul_of_nonneg_right g.budget.inverse (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_assoc,← sq,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.cap (by decide)) ha.le

variable (q : WitnessPulse p pde l K b C M e (past p e) T δ N D₀ H A k i j Y L B u)
include q

theorem in_target (hu : U = sizeCap σ j) (hR : ε ≤ R) (hc : Widths c₀)
    (hh : ∀ i, Neighbors i j → Real.exp (-σ*(i:ℝ)^2) ≤ c₀ i) :
    entryWave p e A k i (turnSize p e (past p e) u j) ∈ boxInputs p R c₀ e := by
  exact g.in_box q.order hu q.near hR hc (hh _ q.near)
    (q.entry_size q.stable (g.entry_span q) g.budget (turnSize_pos _ _ _ _ _).le i)

end LevelTest

namespace LevelTest
variable (g : LevelTest p l b C M N D₀ H L B e σ j U η ε u T A)
include g

theorem realize (h : LevelFamily p S a r s e) (hm : TimedLevel p S e α a r s u)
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
  obtain ⟨v,t,hv,ht,ht'⟩ := hm.sample pde _ hw'
  obtain ⟨w,t',hv',_,ht''⟩ := hm.sample n _ hw'
  obtain ⟨_,hg'⟩ := h.graph
  exact ⟨_,g.in_target q hu hR hc hh,g.separates q (hg n) (h.start pde) (h.start n) he hn hg' hv hv'
    (g.clock_change hs hw ht') ht (g.clock_change hs hw ht'') hθ⟩

end LevelTest

end FoldManifolds
