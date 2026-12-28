module
public import Solution.Realized.Original
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost exponent precedes every trial tolerance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l : ℕ} {K C C₀ h b ρ B r r₀ E₀ : ℝ} {S : Family}
  {R G : Reaction} {κ : Set Reaction} {P₀ : Reaction → Data}

theorem individual_selection (hh : 1/2 < h)
    (hK : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K) :
    Individual h K := by
  intro p ht hπ hm ha
  have hp := hh.trans_eq ht.symm
  have hL : 0 < p.L := hπ.symm ▸ Real.pi_pos
  have hg := hK p ht hπ
  obtain ⟨C₀,hC,hf⟩ := ha.realizes hp hπ hg hm
  have hs := (ha.original hp hL).1
  refine ⟨C₀,hC,fun η hη => ?_⟩
  filter_upwards [hf,hs.all_trials hp hL hg hη] with r hr hr'
  obtain ⟨S,hS,_⟩ := hr
  exact ⟨S,hS,hr' S hS.2.1.1.1⟩

theorem Shared.margins (hp : Shared h b ρ B κ P₀) (hg : G ∈ κ) (hr : R ∈ κ)
    (hm : SectionMargins (P₀ G) K) : SectionMargins (P₀ R) K := by
  have hi := (hp R hr).2.2.2
  have hj := (hp G hg).2.2.2
  unfold SectionMargins at hm ⊢
  rwa [hi.1.trans hj.1.symm,hi.2.1.trans hj.2.1.symm]

end FoldManifolds

