module
public import Solution.Extension.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preserving the entry window while extending the two reactions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}

structure RangeExtension (p : Data) (A V E₀ : ℝ) (R : Reaction) : Prop where
  fast : ContDiff ℝ ∞ R.f
  slow : ContDiff ℝ ∞ R.g
  cut : ∀ x ∈ cutRange p E₀, R.f x = p.R.f x ∧ R.g x = p.R.g x
  frozen : ZeroExtension p A V R
  admissible : Admissible R
  fast_fix : ContDiff ℝ ∞ p.R.f → R.f = p.R.f
  slow_fix : ContDiff ℝ ∞ p.R.g → R.g = p.R.g
  roots : R.f = p.R.f ∨ fullWindow p E₀ ∨ ∀ x ∈ leftEdge p, 0 < R.f x

theorem Extension.edge_preserve {T : Set BoxPoint} (hT : IsCompact T) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ T, x ∈ leftEdge p → 0 < f x) :
    ∃ g : Scalar, ContDiff ℝ ∞ g ∧ EqOn g f T ∧ ∀ x ∈ leftEdge p, 0 < g x := by
  have he : IsClosed (leftEdge p) :=
    isClosed_Icc.prod (isClosed_singleton.prod isClosed_singleton)
  have ho := (isOpen_lt (continuous_const (y := (0:ℝ))) hf.continuous).union he.isOpen_compl
  have ht : T ⊆ {x | 0 < f x} ∪ (leftEdge p)ᶜ := fun x hx =>
    or_iff_not_imp_right.mpr fun hn => hs _ hx (not_not.mp hn)
  obtain ⟨χ,hχ,_,hsub,hb,hc⟩ := cutoff hT ho ht
  refine ⟨fun x => χ x * f x + (1-χ x),
    (hχ.mul hf).add (contDiff_const.sub hχ),fun x hx => ?_,fun x hx => ?_⟩
  · simp [(hc x hx).eq_of_nhds]
  · by_cases hz : χ x = 0
    · simp [hz]
    have hp : 0 < f x := (hsub (subset_closure (show x ∈ Function.support χ from hz))).resolve_right
      (fun h => h hx)
    exact add_pos_of_pos_of_nonneg (mul_pos ((hb x).1.lt_of_ne (Ne.symm hz)) hp)
      (sub_nonneg.mpr (hb x).2)

theorem RangeBox.extend (h : RangeBox p E₀) (hK : AlgebraBound p K)
    (hs : SectionBox p A V L b) (ha : Admissible p.R) :
    ∃ R, RangeExtension p A V E₀ R := by
  obtain ⟨D,hD,hd,C,hC,hc⟩ := ha
  let r := min D (p.d/2)
  have hr : 0 < r := lt_min hD (half_pos h.radius)
  have hr' : r ≤ D := min_le_left _ _
  have ht : IsCompact (extensionSet p A V E₀ r) := h.ext_compact hK
  have hh := fun (x) (hx : x ∈ extensionSet p A V E₀ r) => 
    h.ext_smooth hs (r := r) (fun _ hx => hd _ (closedBall_subset_closedBall hr' hx)) hx
  have Hf : ∃ f : Scalar, ContDiff ℝ ∞ f ∧ EqOn f p.R.f (extensionSet p A V E₀ r) ∧
      (ContDiff ℝ ∞ p.R.f → f = p.R.f) ∧ (f = p.R.f ∨ fullWindow p E₀ ∨
      ∀ x ∈ leftEdge p, 0 < f x) := by
    by_cases hf : ContDiff ℝ ∞ p.R.f
    · exact ⟨p.R.f,hf,fun _ _ => rfl,fun _ => rfl,.inl rfl⟩
    obtain ⟨f,hu,he⟩ := Extension.smooth_on_compact ht (fun x hx => (hh x hx).1)
    by_cases hw : fullWindow p E₀
    · exact ⟨f,hu,he,fun h => (hf h).elim,.inr (.inl hw)⟩
    obtain ⟨g,hg,hg',hp⟩ := Extension.edge_preserve ht hu fun x hx he' =>
      (he hx).symm ▸ h.edge_sign hs ⟨D,hD,hd,C,hC,hc⟩ hw
        ((min_le_right _ _).trans_lt (half_lt_self h.radius)) hx he'
    exact ⟨g,hg,hg'.trans he,fun h => (hf h).elim,.inr (.inr hp)⟩
  have Hg : ∃ g : Scalar, ContDiff ℝ ∞ g ∧ EqOn g p.R.g (extensionSet p A V E₀ r) ∧
      (ContDiff ℝ ∞ p.R.g → g = p.R.g) := by
    by_cases hg : ContDiff ℝ ∞ p.R.g
    · exact ⟨p.R.g,hg,fun _ _ => rfl,fun _ => rfl⟩
    obtain ⟨g,hu,he⟩ := Extension.smooth_on_compact ht (fun x hx => (hh x hx).2)
    exact ⟨g,hu,he,fun h => (hg h).elim⟩
  obtain ⟨f,hf,hef,hff,hw⟩ := Hf
  obtain ⟨g,hg,heg,hgg⟩ := Hg
  have he {x} (hx : x ∈ extensionSet p A V E₀ r) := And.intro (hef hx) (heg hx)
  refine ⟨⟨f,g⟩,hf,hg,fun x hx => he (.inl (.inl hx)),
    ⟨hf,hg,fun u hu v hv => he (.inl (.inr ⟨abs_le.mp hu,abs_le.mp hv,rfl⟩))⟩,
    ⟨r,hr,fun _ _ => ⟨hf.contDiffAt,hg.contDiffAt⟩,C,hC,?_⟩,hff,hgg,hw⟩
  intro u v e hu he'
  change |f (u,v,e) - (u^2-v)| ≤ _
  exact (hef (x := (u,v,e)) (.inr (mem_closedBall_zero_iff.mpr hu))).symm ▸
    hc u v e (hu.trans hr') he'

end FoldManifolds
