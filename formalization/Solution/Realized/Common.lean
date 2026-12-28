module
public import Solution.Realized.Individual
public import Solution.Threshold.Criterion
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selecting all members before choosing a sequence, level or test radius
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l : ℕ} {K C C₀ h b ρ B r r₀ E₀ : ℝ} {S : Family}
  {R G : Reaction} {κ : Set Reaction} {P₀ : Reaction → Data}

theorem Common.selection (hc : Common h b ρ B K l κ P₀) (hh : 1/2 < h)
    (hK : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K) :
    ∃ C₀ r₀ : Reaction → ℝ, (∀ R ∈ κ, 0 < C₀ R ∧ 0 < r₀ R) ∧
      ∀ r : Reaction → ℝ, (∀ R ∈ κ, r R ∈ Ioo 0 (r₀ R)) →
        ∃ S : Reaction → Family, ∀ R ∈ κ,
          Realizes {P₀ R with r := r R} K (C₀ R) (S R) ∧
          (FlatPair R → Sampled (P₀ R) K (r R) (S R)) := by
  obtain ⟨hk,hp,hm,ha⟩ := hc
  have hx (R) (hR : R ∈ κ) : ∃ C₀ r₀ : ℝ, (0 < C₀ ∧ 0 < r₀) ∧
      ∀ r ∈ Ioo 0 r₀, ∃ S, Realizes {P₀ R with r := r} K C₀ S ∧
        (FlatPair R → Sampled (P₀ R) K r S) := by
    obtain ⟨he,ht,hπ,_⟩ := hp R hR
    obtain ⟨C₀,hC,hf⟩ := (ha R hR).realizes (hh.trans_eq ht.symm) hπ
      (hK _ ht hπ) (hp.margins hk.models.2 hR hm)
    obtain ⟨r₀,hr₀,hr⟩ := (nhdsGT_basis _).eventually_iff.mp hf
    refine ⟨C₀,r₀,⟨hC,hr₀⟩,fun r h => ?_⟩
    obtain ⟨S,hs,hi⟩ := hr h
    exact ⟨S,hs,fun h => hi (he.symm ▸ h)⟩
  choose! C₀ r₀ h₀ h₁ using hx
  refine ⟨C₀,r₀,h₀,fun r hr => ?_⟩
  have hs (R) (hR : R ∈ κ) := h₁ R hR _ (hr R hR)
  have : Nonempty Family := (hs _ hk.models.2).nonempty
  choose! S hS using hs
  exact ⟨S,hS⟩

end FoldManifolds
