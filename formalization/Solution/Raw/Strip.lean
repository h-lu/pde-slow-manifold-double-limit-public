module
public import Solution.Raw.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common positive strip for the affine case
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem RawSeries.small_start (h : RawSeries j₀ R₀ δ M C S)
    (h₀ : PathBounds z) (hr : (rootLip p+1)*R₀ ≤ h₀.β/2)
    (he : e ∈ Ioc 0 S.ε₀) (hs : e ∈ Ioc 0 h₀.E₀) (hβ : C*e ≤ h₀.β/2)
    (hw : w₀ ∈ ballN n R₀) (ht : t ∈ Icc 0 (8*h₀.a/e)) :
    ‖rawPath (S.raw e n) w₀ t-rootState p‖ ≤ h₀.D₀ := by
  obtain ⟨g,ha⟩ := h.times e he
  have hl : 1 ≤ rootLip p := h.stable.lip
  have hx : ‖rawPath (S.raw e n) w₀ 0-rootState p‖ ≤ h₀.β := by
    rw [h.start he hw]
    exact (translated_start h.stable.toRootDomain (g.data n) (g.big hw) e).trans
      ((add_le_add ((mul_le_mul_of_nonneg_left hw.2.le (by
        change 0 ≤ rootLip p+1; linarith)).trans hr) (ha.hom.2.1.trans hβ)).trans_eq (add_halves _))
  rw [h.raw] at hx ⊢
  obtain ⟨_,_,hf⟩ := (h₀.small _ hs).2.2 n _ (g.extend (g.big hw).2 n) hx
  exact hf.first_band t ht

theorem Corridor.raw_strip (z : Corridor q) :
    ∀ᶠ R₀ in 𝓝[>] (0:ℝ), ∀ {j₀ : PathBounds z} {δ M C : ℝ} {S : Family},
      RawSeries j₀ R₀ δ M C S →
      ∀ᶠ E in 𝓝[>] (0:ℝ), RawStrip {p with r := R₀} (S.narrow E) := by
  by_cases h : Affine p
  · obtain ⟨ι,hι,hp⟩ := h
    obtain ⟨u,hu,hred⟩ := q.series.reduced_strip hι
    obtain ⟨h₀,hδ⟩ := z.path_bounds (P := fun D₀ _ _ => q.K*D₀ < ι)
      ((tiny_mul q.K hι).mono fun _ h _ _ _ => Eventually.of_forall fun _ => h)
    have ha : 0 < 8*h₀.a := by linarith [h₀.age]
    filter_upwards [Ioc_mem_nhdsGT hu.1,tiny_mul (rootLip p+1) (half_pos h₀.radius)]
      with R₀ hR hr j₀ δ M C S hS
    have hb : 0 < 8*j₀.a := by linarith [j₀.age]
    filter_upwards [Ioc_mem_nhdsGT hS.size.1,Ioc_mem_nhdsGT h₀.time,
      tiny_mul C (half_pos h₀.radius)] with E hE hE' hβ _
    refine ⟨ι,hι,hp,min u (min (8*h₀.a) (8*j₀.a)),
      ⟨lt_min hu.1 (lt_min ha hb),(min_le_left _ _).trans_lt hu.2⟩,?_⟩
    intro e he n w hw θ hθ
    have he' := Ioc_subset_Ioc_right hE.2 he
    have hf := Ioc_subset_Ioc_right hE'.2 he
    have hg := (mul_le_mul_of_nonneg_left he.2 hS.positive.le).trans hβ.le
    obtain ⟨_,hx⟩ := hS.path he' hw
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hθ.2
    obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
    refine ⟨(div_le_div_of_nonneg_right h₄ he.1.le).trans_lt hx.left,?_,?_⟩
    · change InPatch p ι (incoming (S.crit n) w θ)
      rw [hS.crit]
      exact hred n w ⟨hw.1,hw.2.trans_le hR.2⟩ θ ⟨hθ.1,h₁⟩
    exact inPatch_close q.domain.order q.domain.length q.domain.alg
      ((mul_le_mul_of_nonneg_left (hS.small_start h₀ hr.le he' hf hg hw
        ⟨div_nonneg hθ.1 he.1.le,div_le_div_of_nonneg_right h₃ he.1.le⟩)
          q.block.kpos.le).trans_lt hδ)
  exact Eventually.of_forall fun _ {_} {_} {_} {_} {_} _ =>
    Eventually.of_forall fun _ h' => (h h').elim

end FoldManifolds
