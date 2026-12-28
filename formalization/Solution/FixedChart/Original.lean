module
public import Solution.FixedChart.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed-section existence and convergence conclusion for the original member
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}


theorem Enlarged.narrow (h : Enlarged p K S) (he : E ≤ S.ε₀) : Enlarged p K (S.narrow E) := by
  obtain ⟨ρ,hρ,δ,hδ,ht⟩ := h
  exact ⟨ρ,hρ,δ,hδ,fun e h => ht _ (Ioc_subset_Ioc_right he h)⟩

namespace FixedModel
variable (q : FixedModel p K)
theorem strip_size (p : Data) : ∃ ι > 0, Affine p → AffinePatch p ι := by
  by_cases ha : Affine p
  · obtain ⟨ι,hι,hh⟩ := ha
    exact ⟨ι,hι,fun _ => hh⟩
  exact ⟨1,one_pos,fun h => (ha h).elim⟩

theorem strip {ι : ℝ} (hι : 0 < ι) (hp : Affine p → AffinePatch p ι)
    (hh : OnStrip {viaReaction p q.R with r := r} ι S) : InitialStrip {p with r := r} S := by
  intro ha
  obtain ⟨L,f,hs⟩ := q.common.box
  have he := (q.common.extension.resize r).base (q.common.actual.resize r) (hs.resize r)
  have hi (x : FoldManifolds.E) : InPatch {viaReaction p q.R with r := r} ι x →
      InPatch {p with r := r} ι x := by
    change InPatch (viaReaction {p with r := r} q.R) ι x → _
    unfold InPatch
    rw [he]
    exact fun h => h
  obtain ⟨a,ha',ht⟩ := hh
  exact ⟨ι,hι,hp ha,a,ha',fun e he n w hw θ hθ => by
    obtain ⟨h₁,h₂,h₃⟩ := ht e he n w hw θ hθ
    exact ⟨h₁,hi _ h₂,hi _ h₃⟩⟩

theorem fixed_sections (hm : SectionMargins p K) :
    ∃ C₀ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S, S.C₀ = C₀ ∧ FixedSelection q.model r S ∧
      ∀ᶠ E in 𝓝[>] (0:ℝ), SectionA {p with r := r} K (S.narrow E) ∧
        (p.R.f = (quadratic 2).f → Enlarged {p with r := r} K (S.narrow E)) := by
  have hm' : SectionMargins (viaReaction p q.R) q.model.K := by rw [q.algebra]; exact hm
  obtain ⟨C₀,hC,h⟩ := q.model.fixed_selection q.costs hm'
  obtain ⟨ι,hι,hp⟩ := strip_size p
  refine ⟨C₀,hC,?_⟩
  filter_upwards [h _ hι] with r hr
  obtain ⟨S,hS,hs,h₀⟩ := hr
  refine ⟨S,hS,hs,?_⟩
  filter_upwards [q.transfers hs.radius hs.series hs.passage hs.inside,
    Ioc_mem_nhdsGT hs.passage.selection.1.2.1.1] with E hE he
  refine ⟨hE.1.sectionA ((q.strip hι hp h₀).narrow he.2) hE.2,fun hf => ?_⟩
  apply (q.common.extension.resize r).enlarged hf
  intro hf'
  have hv := hs.larger hf'
  rw [q.algebra] at hv
  exact hv.narrow he.2

end FixedModel

end FoldManifolds
