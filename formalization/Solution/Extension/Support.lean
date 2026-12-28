module
public import Solution.Extension.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The extension set and positivity on its intersection with the left root interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}

def frozenRectangle (A V : ℝ) := Icc (-A) A ×ˢ Icc (-V) V ×ˢ ({0} : Set ℝ)

def extensionSet (p : Data) (A V E₀ r : ℝ) :=
  cutRange p E₀ ∪ frozenRectangle A V ∪ closedBall (0 : BoxPoint) r

def leftInterval (p : Data) := Icc (-2*Real.sqrt p.b) (-p.d)

def leftEdge (p : Data) := leftInterval p ×ˢ ({p.b} : Set ℝ) ×ˢ ({0} : Set ℝ)

def fullWindow (p : Data) (E₀ : ℝ) :=
  ∀ u ∈ rootWindow p, ∀ e ∈ Ioc 0 E₀, (u,p.b,e) ∈ cutRange p E₀

theorem RangeBox.ext_compact (h : RangeBox p E₀) (ha : AlgebraBound p K) :
    IsCompact (extensionSet p A V E₀ r) :=
  ((h.compact ha).union (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))).union
    (isCompact_closedBall _ _)

theorem RangeBox.ext_smooth (h : RangeBox p E₀) (hs : SectionBox p A V L b)
    (hr : SmoothOnBox p.R r) (hx : x ∈ extensionSet p A V E₀ r) :
    ContDiffAt ℝ ∞ p.R.f x ∧ ContDiffAt ℝ ∞ p.R.g x := by
  rcases hx with (hx|hx)|hx
  · exact h.smooth _ hx
  · rcases x with ⟨u,v,e⟩
    obtain ⟨hu,hv,he⟩ := hx
    change e = 0 at he
    subst e
    exact hs.original (abs_le.mpr hu) (abs_le.mpr hv)
  · exact hr _ hx

theorem RangeBox.full_or (h : RangeBox p E₀) (hs : Sections p) (hf : ¬ fullWindow p E₀)
    (hx : x ∈ cutRange p E₀) : -2*Real.sqrt p.b < x.1 := by
  by_contra! hn
  apply hf
  intro u hu e he
  have hh := Real.sqrt_pos.mpr hs.1
  exact h.left he hx ⟨hn.trans_lt hu.1,hu.2.le.trans (by linarith)⟩

theorem RangeBox.strict_left (h : RangeBox p E₀) (hs : SectionBox p A V L b)
    (hf : ¬ fullWindow p E₀) (hx : x ∈ cutRange p E₀)
    (hu : x.1 ∈ leftInterval p) : 0 < p.R.f (x.1,p.b,0) := by
  have ha := (le_max_left _ _).trans_lt hs.sections.2.2.1
  have h₀ := hs.sections.base
  have h₁ : x.1 < ub p := by linarith [hu.2,neg_le_abs (ub p)]
  have h₂ := h.full_or hs.sections hf hx
  have h₃ := hs.original ((le_max_left _ _).trans hs.upper.le)
    (show |p.b| ≤ V by rw [abs_of_pos hs.sections.1]; exact hs.vertical.le)
  have hd := hasDerivAt_fast_u h₃.1
  have hn := hasDeriv_neg_left hd (hd.deriv.symm.trans_lt hs.sections.2.2.2.2.1)
  obtain ⟨a,ha',h'⟩ := (hn.and (show ∀ᶠ a in 𝓝[<] ub p, a ∈ Ioo x.1 (ub p) from
    Ioo_mem_nhdsLT h₁)).exists
  rw [h₀.2] at ha'
  by_contra! he
  have hc : ContinuousOn (fun z => p.R.f (z,p.b,0)) (Icc x.1 a) :=
    fun z hz => (hasDerivAt_fast_u (h.smooth _ (h.center hx
      ⟨hz.1,hz.2.trans (h'.2.trans hs.sections.negative).le⟩)).1).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he'⟩ := intermediate_value_Icc h'.1.le hc ⟨he,ha'.le⟩
  exact (hu.2.trans_lt h'.2).ne (hs.sections.2.2.2.1.unique
    ⟨⟨h₂.trans_le hu.1,hu.2.trans_lt (h'.2.trans h₀.1.2)⟩,he'⟩ h₀)

theorem RangeBox.edge_sign (h : RangeBox p E₀) (hs : SectionBox p A V L b)
    (ha : Admissible p.R) (hf : ¬ fullWindow p E₀) (hr : r < p.d)
    (hx : x ∈ extensionSet p A V E₀ r) (he : x ∈ leftEdge p) : 0 < p.R.f x := by
  rcases x with ⟨u,v,e⟩
  obtain ⟨hu,hv,he⟩ := he
  change v = p.b at hv
  change e = 0 at he
  subst v e
  rcases hx with (hx|hx)|hx
  · exact h.strict_left hs hf hx hu
  · have hh := (le_max_left _ _).trans_lt hs.sections.2.2.1
    exact hs.left_pos ha (abs_le.mpr hx.1) (by linarith [hu.2,neg_le_abs (ub p)])
  · have h₁ := mem_closedBall_zero_iff.mp hx
    rw [Prod.norm_mk,Real.norm_eq_abs] at h₁
    linarith [(max_le_iff.mp h₁).1,hu.2,neg_le_abs u]

end FoldManifolds

