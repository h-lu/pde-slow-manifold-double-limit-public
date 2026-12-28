module
public import Solution.FullThreshold.Boundary
public import Solution.SmallerRank.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity and sufficiency for each test on unrestricted joint sequences
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {K : Set Reaction} {l : ℕ} {h b ρ B C d : ℝ}
  {P₀ : Reaction → Data} {C₀ : Reaction → ℝ} {S : Reaction → Family}
  {F : Reaction} {e : ℕ → ℝ} {N : ℕ → ℕ} {r : Reaction → ℝ}


theorem Rich.criterion_of_obstruction (hk : Rich l K)
    (hp : Shared h b ρ B K P₀) (hh : 1/2 < h)
    (hb : 0 < b) (hρ : 0 < ρ) (hB : 0 < B) (hr : ∀ G ∈ K, 0 < (P₀ G).r)
    (ht : ∀ G ∈ K, Realizes (P₀ G) C (C₀ G) (S G))
    (hF : F ∈ K) (hw : BandObstruction (P₀ F) (S F))
    (hboundary : Boundary K P₀ S) : Criterion K P₀ S := by
  intro e N hj i
  constructor
  · intro hall
    rcases resolution_strict_or_zero hk hp hh hρ ht hboundary hj hall with hs|⟨φ,hφ,hlim⟩
    · exact hs
    obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hp F hF
    obtain ⟨R,hR,hres⟩ := hall F hF
    rw [hp.same_ratio hk.models.2 hF] at hlim
    exact False.elim (hw.unresolved_zero h₂ (hB.trans_eq h₅.symm) (hh.trans_eq h₁.symm)
      (hb.trans_eq h₃.symm) (hρ.trans_eq h₄.symm) (ht F hF) (hj.subseq hφ) hlim hR i
        (hres.subseq hφ))
  · intro hs G hG
    obtain ⟨R,hR,hres⟩ := strict_implies_resolution hk hp hr ht hj hs G hG
    exact ⟨R,hR,hres i⟩

end FoldManifolds
