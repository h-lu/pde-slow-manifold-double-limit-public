module
public import Solution.FullThreshold.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the family and the threshold tests in the prescribed order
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


theorem Common.full_selection (hc : Common h b ρ B C l K P₀) (hh : 1/2 < h)
    (hC : 1 ≤ C) (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C) :
    ∃ C₀ r₀ : Reaction → ℝ, (∀ R ∈ K, 0 < C₀ R ∧ 0 < r₀ R) ∧
      ∀ r : Reaction → ℝ, (∀ R ∈ K, r R ∈ Ioo 0 (r₀ R)) →
        let P₁ := fun R => { P₀ R with r := r R }
        ∃ S : Reaction → Family, (∀ R ∈ K, Realizes (P₁ R) C (C₀ R) (S R)) ∧
          Boundary K P₁ S ∧ Criterion K P₁ S := by
  obtain ⟨C₀,r₀,h₀,hsel⟩ := hc.selection hh ha
  refine ⟨C₀,r₀,h₀,fun r hr => ?_⟩
  obtain ⟨S,hs⟩ := hsel r hr
  let P₁ := fun R => {P₀ R with r := r R}
  have ht (R) (hR : R ∈ K) : Realizes (P₁ R) C (C₀ R) (S R) := (hs R hR).1
  have hi (R) (hR : R ∈ K) : 0 < (P₁ R).r := (hr R hR).1
  obtain ⟨hk,hp,hm,hav⟩ := hc
  have hx := hp.with_radius r
  obtain ⟨hb,hρ,hB⟩ := (hav _ hk.models.2).signs
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hp _ hk.models.2
  rw [h₁] at hb
  rw [h₂] at hρ
  rw [h₃] at hB
  have hB' := zero_lt_one.trans_le hB
  obtain ⟨a,ha',hF,hf⟩ := hk.fixed_flat_pair hB'
  let F := flatReaction B a
  obtain ⟨hR,_,hπ,_,_,hBF⟩ := hp F hF
  have hw : BandObstruction (P₁ F) (S F) :=
    ((hs F hF).2 hf).obstruction hπ (hB.trans_eq hBF.symm) hC (hp.margins hk.models.2 hF hm)
      ha' (by rw [hBF]; exact hR)
  have hbound := hk.boundary_of_obstruction hx hh hb hρ hB' hi ht hF hw hf
  exact ⟨S,ht,hbound,hk.criterion_of_obstruction hx hh hb hρ hB' hi ht hF hw hbound⟩

end FoldManifolds
