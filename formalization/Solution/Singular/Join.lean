module
public import Solution.Singular.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joining equal-time and equal-mean comparisons on the regular strip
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
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

def Corridor.joinPrice (z : Corridor q) (A : ℝ) := A+(2*baseSlope p+2)*(A/z.c)
def Corridor.arcPrice (z : Corridor q) (A c : ℝ) :=
  1+max (z.joinPrice A) (q.pairPrice A c)

namespace CoupledRun
variable (m₀ : CoupledRun z a r D₀ ι R c A e n w₀ Y Z t u T)
include m₀

theorem join_point (hδ : A*delay p e ≤ z.c*a) :
    ∃ τ ∈ Icc (5*a/e) (7*a/e), aMean (Z (6*a)) = aMean (Y τ) ∧
      |e*(τ-6*a/e)| ≤ (A/z.c)*delay p e := by
  have ha := m₀.age
  have he := m₀.step
  have h₁ : 3*a/e ≤ 5*a/e := div_le_div_of_nonneg_right (by linarith) he.le
  have h₂ : 5*a/e ≤ 6*a/e := div_le_div_of_nonneg_right (by linarith) he.le
  have h₃ : 6*a/e ≤ 7*a/e := div_le_div_of_nonneg_right (by linarith) he.le
  have h₄ : 7*a/e ≤ 8*a/e := div_le_div_of_nonneg_right (by linarith) he.le
  have hi := h₄.trans m₀.at_eight.le
  have hb := (aMean_difference _ _).trans (m₀.early (6*a/e)
    ⟨m₀.before_five.trans h₂,h₃.trans h₄⟩)
  rw [mul_div_cancel₀ _ he.ne',abs_sub_comm] at hb
  obtain ⟨v,hv,hh,h₅⟩ := m₀.flight.rise.bracket ⟨h₁,h₂.trans (h₃.trans hi)⟩
    ⟨h₂,h₃.trans hi⟩ ⟨h₃,hi⟩ hb (hδ.trans_eq (by field_simp; ring))
    (hδ.trans_eq (by field_simp; ring))
  refine ⟨v,hv,hh,?_⟩
  rw [abs_mul,abs_of_pos he,div_mul_eq_mul_div,le_div_iff₀ z.positive]
  linarith only [h₅]

theorem prices : A ≤ z.joinPrice A ∧ z.joinPrice A ≤ z.arcPrice A c ∧
    q.pairPrice A c ≤ z.arcPrice A c := by
  have hx := le_add_of_nonneg_left (a := max (z.joinPrice A) (q.pairPrice A c)) zero_le_one
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by linarith [q.block.tests.sections.slope])
    (div_pos m₀.price z.positive).le),(le_max_left _ _).trans hx,(le_max_right _ _).trans hx⟩

theorem band (hs : s ∈ Icc (3*a/e) (8*a/e)) (hv : v ∈ Icc (3*a/e) (8*a/e))
    (ht : |e*(v-s)| ≤ (A/z.c)*delay p e) :
    ‖Y v-Z (e*s)‖ ≤ z.joinPrice A*delay p e := by
  have hi : Icc (3*a/e) (8*a/e) ⊆ Icc (3*a/e) u := Icc_subset_Icc_right m₀.at_eight.le
  have h₁ := m₀.flight.fast_band hs hv
  have h₂ := m₀.flight.slow_band m₀.sweep.slow (hi hs) (hi hv)
  have h₃ := pair_norm_le (Y v-Y s)
  rw [fast_sub,slow_sub] at h₃
  have h₄ := m₀.early s (Icc_subset_Icc_left m₀.flight.positive_start.le hs)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y s) _).trans ?_
  unfold Corridor.joinPrice
  linarith only [h₁,h₂,h₃,h₄,ht,mul_le_mul_of_nonneg_left ht q.block.tests.sections.slope.le]

theorem join (hδ : A*delay p e ≤ z.c*a) :
    ∃ τ ∈ Icc (5*a/e) (7*a/e), aMean (Z (6*a)) = aMean (Y τ) ∧
      ∃ φ, TimeChange 0 (6*a/e) 0 τ φ ∧
        ∀ s ∈ Icc 0 (6*a/e), ‖Y (φ s)-Z (e*s)‖ ≤ z.arcPrice A c*delay p e := by
  obtain ⟨τ,hτ,hx,hh⟩ := m₀.join_point hδ
  have ha := m₀.age
  have he := m₀.step
  have h₁ : 3*a/e < 6*a/e := (div_lt_div_iff_of_pos_right he).mpr (by linarith)
  have h₂ : 3*a/e < τ :=
    ((div_lt_div_iff_of_pos_right he).mpr (show 3*a < 5*a by linarith)).trans_le hτ.1
  have h₃ : τ ≤ 8*a/e := hτ.2.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have h₄ : 6*a/e ≤ 8*a/e := div_le_div_of_nonneg_right (by linarith) he.le
  obtain ⟨ψ,hψ,hb⟩ := TimeChange.line h₁ h₂ e
  obtain ⟨φ,hφ,hl,hr⟩ := (TimeChange.refl m₀.flight.positive_start.le).splice hψ
  refine ⟨τ,hτ,hx,φ,hφ,fun s hs => ?_⟩
  rcases le_total s (3*a/e) with h|h
  · rw [hl ⟨hs.1,h⟩]
    exact (m₀.early _ (Icc_subset_Icc_right h₄ hs)).trans
      (mul_le_mul_of_nonneg_right (m₀.prices.1.trans m₀.prices.2.1) m₀.positive.le)
  have hi : s ∈ Icc (3*a/e) (6*a/e) := ⟨h,hs.2⟩
  rw [hr hi]
  exact (m₀.band (Icc_subset_Icc_right h₄ hi) (Icc_subset_Icc_right h₃ (hψ.maps hi))
    ((hb _ hi).trans hh)).trans (mul_le_mul_of_nonneg_right m₀.prices.2.1 m₀.positive.le)

end CoupledRun

end FoldManifolds

