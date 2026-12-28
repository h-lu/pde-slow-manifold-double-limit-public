module
public import Solution.Realized.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single realization at every sufficiently small radius for the original reaction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l : ℕ} {K C C₀ h b ρ B r r₀ E₀ : ℝ} {S : Family}
  {R G : Reaction} {κ : Set Reaction} {P₀ : Reaction → Data}

theorem FixedModel.realizes (u : FixedModel p K) (hπ : p.L = Real.pi) (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S,
      Realizes {p with r := r} K C₀ S ∧ (FlatPair p.R → Sampled p K r S) := by
  obtain ⟨C₀,hC,ht⟩ := u.sections_abc hm
  have hx := u.model.domain.toCutDomain.smooth_box
    ((le_max_left _ _).trans_lt u.model.block.tests.sections.2.2.1)
  refine ⟨C₀,hC,?_⟩
  filter_upwards [ht,hx] with r hr hs
  obtain ⟨S,hS,hf,z,j₀,hj⟩ := hr
  obtain ⟨E₀,hp,ha,hg⟩ := hj.exists
  have hi := hf.sufficient hπ u.first hs hp
  exact ⟨hitFamily (S.narrow E₀),⟨hS,ha,(u.common.extension.resize r).sufficient hi,hg⟩,
    u.sample hs hf hp⟩

theorem Available.realizes (ha : Available p) (hh : 1/2 < p.h) (hπ : p.L = Real.pi)
    (hK : AlgebraBound p K) (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S,
      Realizes {p with r := r} K C₀ S ∧ (FlatPair p.R → Sampled p K r S) := by
  obtain ⟨u⟩ := ha.fixed_model hh (by rw [hπ]; exact Real.pi_pos) hK
  exact u.realizes hπ hm

end FoldManifolds

