module
public import Solution.BandLimits.Boundary
public import Solution.Threshold.Above
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One subsequence and one flat reaction on all sufficiently small balls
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


theorem Shared.same_ratio (hp : Shared h b ρ B K P₀) {G : Reaction} (hF : F ∈ K) (hG : G ∈ K)
    (e : ℕ → ℝ) (N : ℕ → ℕ) : ratio (P₀ F) e N = ratio (P₀ G) e N := by
  obtain ⟨_,_,h₁,_,_,h₂⟩ := hp F hF
  obtain ⟨_,_,h₃,_,_,h₄⟩ := hp G hG
  exact ratio_shared (h₁.trans h₃.symm) (h₂.trans h₄.symm)

theorem Rich.boundary_of_obstruction (hk : Rich l K)
    (hp : Shared h b ρ B K P₀) (hh : 1/2 < h)
    (hb : 0 < b) (hρ : 0 < ρ) (hB : 0 < B) (hr : ∀ G ∈ K, 0 < (P₀ G).r)
    (ht : ∀ G ∈ K, Realizes (P₀ G) C (C₀ G) (S G))
    (hF : F ∈ K) (hw : BandObstruction (P₀ F) (S F))
    (hf : FlatPair F) : Boundary K P₀ S := by
  intro e N hj d hd hlim
  rcases lt_or_ge b ((2*h+2)*d) with hu|hu
  · exact boundary_above hk hp hh hb hB hr ht hu e N
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hp F hF
  obtain ⟨_,_,_,hb',hρ',_⟩ := hp _ hk.models.2
  have hc : SectionCore (P₀ F) C (S F) := (ht F hF).2.1.1.1.1
  have hθ {R : ℝ} (hR : R ∈ Ioc 0 ((P₀ F).r/4)) :=
    hc.theta_strict (hh.trans_eq h₁.symm) h₂ (h₀.symm ▸ hf) (hb.trans_eq h₃.symm) hR
  have hx : Tendsto (ratio (P₀ F) e N) atTop (𝓝 d) := by
    rw [hp.same_ratio hF hk.models.2]; exact hlim
  have hr' := hr F hF
  refine ⟨id,strictMono_id,F,hF,hf,(P₀ F).r/4,⟨by positivity,le_rfl⟩,fun R hR => ?_⟩
  change (P₀ (quadratic 2)).b < _ ∧ _
  refine ⟨(hb'.trans h₃.symm).trans_lt (hθ hR),fun _ => ?_⟩
  have hi := hw.boundary h₂ (hB.trans_eq h₅.symm) (hρ.trans_eq h₄.symm) (ht F hF) hj hd hx
    (by rw [h₁,h₃]; exact hu) hR
  rw [h₄,hρ'.symm] at hi
  exact hi

end FoldManifolds
