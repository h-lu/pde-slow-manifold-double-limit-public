module
public import Solution.Passage.Sign
public import Solution.Tangent.Hits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar crossings with strictly negative derivative at every zero
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {f : ℝ → ℝ} {l u x y : ℝ}

theorem negative_to_right (hc : ContinuousOn f (Icc l u))
    (hd : ∀ z ∈ Icc l u, f z = 0 → ∃ d < 0, HasDerivAt f d z)
    (hx : x ∈ Icc l u) (hz : f x = 0) (hy : y ∈ Icc l u) (hlt : x < y) : f y < 0 := by
  obtain ⟨d,hd₀,h₀⟩ := hd x hx hz
  obtain ⟨s,hs,hs'⟩ := ((hasDeriv_pos_right h₀.neg (neg_pos.mpr hd₀)).and
    (show ∀ᶠ s in 𝓝[>] x, s ∈ Ioo x y from Ioo_mem_nhdsGT hlt)).exists
  rw [Pi.neg_apply,Pi.neg_apply,hz,neg_zero] at hs
  have hI : Icc s y ⊆ Icc l u := Icc_subset_Icc (hx.1.trans hs'.1.le) hy.2
  by_contra! hn
  obtain ⟨t,ht,hh⟩ := exists_first (hc.mono hI) (neg_pos.mp hs) hn hs'.2.le
  obtain ⟨r,hr,he⟩ := hd t (hI ⟨ht.1.le,ht.2⟩) hh.2.1
  obtain ⟨z,hz',hsz⟩ := ((hasDeriv_neg_left he hr).and
    (show ∀ᶠ z in 𝓝[<] t, z ∈ Ioo s t from Ioo_mem_nhdsLT ht.1)).exists
  rw [hh.2.1] at hz'
  exact hz'.not_ge (hh.2.2 z ⟨hsz.1.le,hsz.2⟩).le

theorem negative_zero_unique (hc : ContinuousOn f (Icc l u))
    (hd : ∀ z ∈ Icc l u, f z = 0 → ∃ d < 0, HasDerivAt f d z)
    (hx : x ∈ Icc l u) (hz : f x = 0) (hy : y ∈ Icc l u) (hy' : f y = 0) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((negative_to_right hc hd hx hz hy h).ne hy')
  · exact h
  · exact False.elim ((negative_to_right hc hd hy hy' hx h).ne hz)

theorem negative_zero_exists (hlu : l < u) (hc : ContinuousOn f (Icc l u))
    (hd : ∀ z ∈ Icc l u, f z = 0 → ∃ d < 0, HasDerivAt f d z)
    (hl : 0 < f l) (hu : f u < 0) :
    ∃ x ∈ Ioo l u, f x = 0 ∧ ∀ y ∈ Icc l u, f y = 0 ↔ y = x := by
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hlu.le hc ⟨hu.le,hl.le⟩
  have h₁ : l ≠ x := by rintro rfl; exact hl.ne hz.symm
  have h₂ : x ≠ u := by rintro rfl; exact hu.ne hz
  exact ⟨x,⟨hx.1.lt_of_ne h₁,hx.2.lt_of_ne h₂⟩,hz,fun y hy =>
    ⟨fun he => negative_zero_unique hc hd hy he hx hz,fun he => he.symm ▸ hz⟩⟩

end FoldManifolds

