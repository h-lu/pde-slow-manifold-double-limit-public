module
public import Solution.Jet.Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative spanning of a low mode by two approximate columns
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}


structure PlaneBasis (a b c d K : ℝ) : Prop where
  first : |a|+|b| ≤ K
  second : |c|+|d| ≤ K
  inverse : 1 ≤ K*|a*d-b*c|

theorem singlePair_linear (m : ℕ) (a b c d x y : ℝ) :
    x • singlePair m a b + y • singlePair m c d =
      singlePair m (x*a+y*c) (x*b+y*d) := by
  apply pt_ext <;> simp only [singlePair,WithLp.add_fst,WithLp.add_snd,WithLp.smul_fst,
    WithLp.smul_snd,pt_fst,pt_snd,smul_smul,add_smul]

namespace PlaneBasis
variable (h : PlaneBasis a b c d K)
include h

theorem nn : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h.first

theorem nonzero : a*d-b*c ≠ 0 := by
  intro he
  have hi := h.inverse
  rw [he,abs_zero,mul_zero] at hi
  norm_num at hi

theorem coefficient (he : |s|+|t| ≤ K) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    |(α*t-β*s)/(a*d-b*c)| ≤ K^2 := by
  rw [abs_div,div_le_iff₀ (abs_pos.mpr h.nonzero)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hi := mul_le_of_le_one_left (abs_nonneg t) hα
  have hj := mul_le_of_le_one_left (abs_nonneg s) hβ
  linarith only [hi,hj,he,mul_le_mul_of_nonneg_left h.inverse h.nn]

theorem resolve (m : ℕ) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    ∃ x y : ℝ, |x| ≤ K^2 ∧ |y| ≤ K^2 ∧ (b = 0 → β = 0 → y = 0) ∧
      x • singlePair m a b + y • singlePair m c d = singlePair m α β := by
  refine ⟨(α*d-β*c)/(a*d-b*c),-((α*b-β*a)/(a*d-b*c)),
    h.coefficient h.second hα hβ,?_,fun hb hβ => by simp [hb,hβ],?_⟩
  · rw [abs_neg]; exact h.coefficient h.first hα hβ
  rw [singlePair_linear]
  congr 1 <;> rw [neg_mul,← sub_eq_add_neg,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← sub_div,div_eq_iff h.nonzero] <;> ring

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {P : U →L[ℝ] E}

theorem near (hη : 0 ≤ η) (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (ha : ∃ v, ‖P v-singlePair m a b‖ ≤ η)
    (hb : (b = 0 ∧ β = 0) ∨ ∃ v, ‖P v-singlePair m c d‖ ≤ η) :
    ∃ v, ‖P v-singlePair m α β‖ ≤ 2*K^2*η := by
  obtain ⟨x,y,hx,hy,h₀,he⟩ := h.resolve m hα hβ
  obtain ⟨v,hv⟩ := ha
  have hs {x : ℝ} (hx : |x| ≤ K^2) {u : E} (hu : ‖u‖ ≤ η) : ‖x • u‖ ≤ K^2*η := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hx hu (norm_nonneg _) (sq_nonneg _)
  obtain ⟨w,hw⟩ : ∃ w, ‖P w-y • singlePair m c d‖ ≤ K^2*η := by
    rcases hb with ⟨hb,hβ'⟩|⟨u,hu⟩
    · exact ⟨0,by rw [map_zero,h₀ hb hβ',zero_smul,sub_self,norm_zero]; positivity⟩
    exact ⟨y • u,by rw [map_smul,← smul_sub]; exact hs hy hu⟩
  refine ⟨x • v+w,?_⟩
  rw [← he,map_add,map_smul,add_sub_add_comm,← smul_sub,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs hx hv) hw)

end PlaneBasis

end FoldManifolds
