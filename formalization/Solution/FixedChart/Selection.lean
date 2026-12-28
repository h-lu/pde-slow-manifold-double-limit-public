module
public import Solution.FixedChart.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixing the exponent and the homogeneous passage before all radii and ranks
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


variable {ι : ℝ} {q : PreparedModel p}

structure FixedSelection (q : PreparedModel p) (r : ℝ) (S : Family) : Prop where
  series : S.crit = q.κ
  radius : r ∈ Ioc 0 q.R
  charts : ∃ H a T c δ W g,
    FixedStopped {p with r := r} q.l q.K q.b q.C q.M H a T c δ W g ∧
    S = stoppedFamily {p with r := r} W g
  inside : ∀ e ∈ Ioc 0 S.ε₀, ∀ t ∈ Icc (past p e) (S.endA e), |S.A e t| ≤ p.d
  larger : p.R.f = (quadratic 2).f → Enlarged {p with r := r} q.K S

theorem FixedSelection.passage (h : FixedSelection q r S) :
    PassageFamily {p with r := r} q.K S := by
  obtain ⟨_,_,_,_,_,_,_,hc,rfl⟩ := h.charts
  exact hc.passage

theorem PreparedModel.fixed_selection (q : PreparedModel p)
    (hc : FiniteCosts p) (hm : SectionMargins p q.K) :
    ∃ C₀ > 0, ∀ ι > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ S, S.C₀ = C₀ ∧ FixedSelection q r S ∧ OnStrip {p with r := r} ι S := by
  obtain ⟨C₀,h₀,c,hc',η,hη,H,hH,h⟩ := hc.bands q.domain
  obtain ⟨u,hu⟩ := base_band_choice h q.domain.toCutDomain hc.1 hH
    q.block.tests.sections q.reaction hm
  obtain ⟨δ,_,hf⟩ := u.fixed_stop (κ := q.κ) (H₀ := H) (c₀ := c) (η := η)
    (l := q.l) (K := q.K) (b := q.b) (C := q.C) (M := q.M)
    ⟨q.domain,q.block.tests.sections,q.reaction,h₀,hc.1,hη,h,q.series.input p.B⟩
  refine ⟨C₀,h₀,fun ι hι => ?_⟩
  filter_upwards [hf,q.on_strip u.c hι,Ioc_mem_nhdsGT q.series.radius] with r hr hs hR
  obtain ⟨E,hE,he⟩ := hr
  obtain ⟨T,hT,ht⟩ := hs
  let W := u.family r (min E T) q.κ (fun _ _ => ⟨0,0,0⟩)
  have hi : min E T ∈ Ioc 0 E := ⟨lt_min hE.1 hT,min_le_left _ _⟩
  obtain ⟨g,hg⟩ := he (fun _ _ => ⟨0,0,0⟩) _ hi
  let S := stoppedFamily {p with r := r} W g
  have hm : S.ε₀ ≤ u.E := hi.2.trans hE.2
  refine ⟨S,rfl,⟨rfl,hR,⟨H,u.c,u.M,c,δ,W,g,hg,rfl⟩,?_,
    fun he => hu he S hm rfl rfl r⟩,ht _ _ _ _ W g hg rfl (min_le_right _ _)⟩
  intro e he t ht
  have ha := u.anchor e (Ioc_subset_Ioc_right hm he)
  exact (ha.range t (Icc_subset_Icc_right ha.larger.1.le ht)).1.le.trans u.inside.2.le

end FoldManifolds

