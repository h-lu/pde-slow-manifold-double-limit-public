module
public import Solution.Alignment.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal means after a short change of the initial clock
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

def timeSlip (e : ℝ) (φ : ℝ → ℝ) (v : ℝ) := e*(φ v-v)
def earlier (φ : ℝ → ℝ) (v : ℝ) := min v (φ v)

structure Aligned (z : Corridor q) (a r D₀ ι e : ℝ) (n m : ℕ) (Y Z : Path)
    (t u t' u' s Δ τ τ' : ℝ) (φ : ℝ → ℝ) : Prop extends
    FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ where
  start : 3*a/e ≤ τ
  start' : 3*a/e ≤ τ'
  change : TimeChange τ t τ' t' φ
  equal : ∀ v ∈ Icc τ t, aMean (Y v) = aMean (Z (φ v))
  curve : TimeCurve τ t φ (fun v => meanSpeed p n e Y v/meanSpeed p m e Z (φ v))

theorem FlightPair.align (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (hτ : τ ∈ Icc (3*a/e) t) (hτ' : τ' ∈ Icc (3*a/e) t')
    (he : aMean (Y τ) = aMean (Z τ')) :
    ∃ φ, Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ := by
  have h₁ := h.first.rise.restrict hτ.1 h.first.exit.2.le hτ.2
  have h₂ := h.second.rise.restrict hτ'.1 h.second.exit.2.le hτ'.2
  obtain ⟨φ,hφ,hi,hc⟩ := h₁.align h₂ he (h.first.first.2.1.trans h.second.first.2.1.symm)
  exact ⟨φ,h,hτ.1,hτ'.1,hφ,hi,hc⟩

theorem Rising.bracket (h : Rising a b c φ φ') (hs : s ∈ Icc a b)
    (hu : u ∈ Icc s b) (ht : t ∈ Icc u b) (hδ : |v-φ u| ≤ δ)
    (hl : δ ≤ c*(u-s)) (hr : δ ≤ c*(t-u)) :
    ∃ t' ∈ Icc s t, v = φ t' ∧ c*|t'-u| ≤ δ := by
  have hu' := Icc_subset_Icc_left hs.1 hu
  have hi := abs_le.mp hδ
  have hw : v ∈ Icc (φ s) (φ t) :=
    ⟨by linarith [h.gain hs hu],by linarith [h.gain hu' ht]⟩
  obtain ⟨t',ht',he⟩ := h.change.restrict hs ⟨hu.1.trans ht.1,ht.2⟩ |>.onto hw
  refine ⟨t',ht',he.symm,?_⟩
  rcases le_total u t' with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith only [hi.2,h.gain hu' (t := t') ⟨hh,ht'.2.trans ht.2⟩,he]
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith only [hi.1,h.gain (Icc_subset_Icc hs.1 ht.2 ht') ⟨hh,hu.2⟩,he]

theorem FlightPair.same_mean (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (he : e ≤ D₀) (hc : StripGain p q.l q.b q.C D₀ c)
    (hΔ : initialGain p q.l q.b q.C c * Δ ≤ z.c*a) :
    ∃ τ' ∈ Icc (3*a/e) (5*a/e), ∃ φ,
      Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ (4*a/e) τ' φ ∧
      |timeSlip e φ (4*a/e)| ≤ (initialGain p q.l q.b q.C c / z.c)*Δ := by
  have ha := h.first.age
  have hp := h.first.rate
  have h₃ : 3*a/e ≤ 4*a/e := div_le_div_of_nonneg_right (by linarith) hp.le
  have h₄ : 4*a/e ≤ 5*a/e := div_le_div_of_nonneg_right (by linarith) hp.le
  have h₅ : 5*a/e ≤ 8*a/e := div_le_div_of_nonneg_right (by linarith) hp.le
  have hu := h₅.trans h.second.left.le
  have hu' := hu.trans h.second.exit.2.le
  have hv := (observed_mean h.pair.order.2 _ _).trans (h.initial he hc (T := 4*a/e)
    ⟨h.first.positive_start.le.trans h₃,h₄.trans h₅⟩)
  obtain ⟨v,hw,hv',hh⟩ := h.second.rise.bracket (left_mem_Icc.mpr h.second.in_range)
    ⟨h₃,h₄.trans hu'⟩ ⟨h₄,hu'⟩ hv (hΔ.trans_eq (by field_simp; ring))
    (hΔ.trans_eq (by field_simp; ring))
  obtain ⟨φ,hφ⟩ := h.align (τ := 4*a/e) (τ' := v)
    ⟨h₃,h₄.trans (h₅.trans h.first.left.le)⟩ ⟨hw.1,hw.2.trans hu⟩ hv'
  refine ⟨v,hw,φ,hφ,?_⟩
  rw [timeSlip,hφ.change.left,abs_mul,abs_of_pos hp,div_mul_eq_mul_div,le_div_iff₀ z.positive]
  linarith only [hh]

end FoldManifolds

