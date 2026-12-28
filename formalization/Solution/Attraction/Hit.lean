module
public import Solution.Attraction.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A first-hit time estimate using only physical velocities
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

theorem no_return_lower (hc : ContinuousOn f (Icc s t)) (hf : a < f s) (hp : 0 < c)
    (hd : ∀ u ∈ Ioo s t, a < f u → ∃ v, HasDerivAt f v u ∧ c ≤ v)
    (ht : s ≤ t) : c*(t-s) ≤ f t-f s := by
  have hi (r) (hr : r ∈ Ioc s t) (hh : ∀ u ∈ Ioo s r, a < f u) :
      c*(r-s) ≤ f r-f s := by
    have hd' (u) (hu : u ∈ Ioo s r) := hd _ ⟨hu.1,hu.2.trans_le hr.2⟩ (hh _ hu)
    obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hr.1
      (hc.mono (Icc_subset_Icc_right hr.2)) (fun u hu => by
        obtain ⟨w,hw,_⟩ := hd' u hu
        exact hw.differentiableAt.hasDerivAt)
    obtain ⟨w,hw,hw'⟩ := hd' _ hv
    rw [hw.deriv] at hv'
    exact (le_div_iff₀ (sub_pos.mpr hr.1)).mp (hw'.trans hv'.le)
  rcases ht.eq_or_lt with h|h
  · rw [h,sub_self,sub_self,mul_zero]
  apply hi _ ⟨h,le_rfl⟩
  intro u hu
  by_contra! hn
  obtain ⟨r,hr,hf'⟩ := exists_first (hc.neg.mono (Icc_subset_Icc_right hu.2.le))
    (neg_lt_neg hf) (neg_le_neg hn) hu.1.le
  have h₁ := hi r ⟨hr.1,hr.2.trans hu.2.le⟩ (fun w hw =>
    neg_lt_neg_iff.mp (hf'.2.2 w ⟨hw.1.le,hw.2⟩))
  have h₂ : f r = a := neg_injective hf'.2.1
  linarith [mul_pos hp (sub_pos.mpr hr.1)]

theorem PhysicalCrossing.remaining (h : PhysicalCrossing p n e d σ c r η Y t u)
    (hc : 0 < c) (hs : s ∈ Icc 0 t) (hρ : p.ρ/2 < aMean (Y s)) :
    c*(t-s) ≤ p.ρ-aMean (Y s) := by
  have hi := no_return_lower (a := p.ρ/2)
    (h.trace.cont.mono (Icc_subset_Icc hs.1 h.exit.2.le)) hρ hc
    (fun w hw hh => by
      have hm : w ∈ Ioo 0 u := ⟨hs.1.trans_lt hw.1,hw.2.trans h.exit.2⟩
      exact ⟨_,h.full.aMean_derivative hm,h.speed w (Ioo_subset_Icc_self hm) hh.le⟩) hs.2
  rwa [h.first.2.1] at hi

theorem hit_difference {t' u' : ℝ} (h : PhysicalCrossing p n e d σ c r η Y t u)
    (h' : PhysicalCrossing p n e d σ c r η Z t' u') (hc : 0 < c)
    (hs : ‖Y (min t t')-Z (min t t')‖ ≤ R) (hr : R < p.ρ/2) :
    c*|t-t'| ≤ R := by
  have hi := abs_le.mp ((aMean_difference _ _).trans hs)
  have h₁ : aMean (Y t) = p.ρ := h.first.2.1
  have h₂ : aMean (Z t') = p.ρ := h'.first.2.1
  rcases le_total t t' with h₀|h₀
  · rw [min_eq_left h₀,h₁] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr h₀),neg_sub]
    exact (h'.remaining hc ⟨h.exit.1.le,h₀⟩ (by linarith [hi.2])).trans hi.2
  · rw [min_eq_right h₀,h₂] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    exact (h.remaining hc ⟨h'.exit.1.le,h₀⟩ (by linarith [hi.1])).trans (by linarith [hi.1])

end FoldManifolds

