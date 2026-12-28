module
public import Solution.Singular.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Using the inverse of the physical mean up to first exit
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

namespace CoupledRun
variable (m₀ : CoupledRun z a r D₀ ι R c A e n w₀ Y Z t u T)
include m₀

theorem inverse_mean (hτ : τ ∈ Icc (5*a/e) (7*a/e))
    (hτ' : aMean (Z (6*a)) = aMean (Y τ)) :
    ∃ ψ, TimeChange (aMean (Z (6*a))) p.ρ τ t ψ ∧
      ∀ v ∈ Icc (aMean (Z (6*a))) p.ρ, aMean (Y (ψ v)) = v := by
  have h₁ : 3*a/e ≤ τ :=
    (div_le_div_of_nonneg_right (by linarith [m₀.age]) m₀.step.le).trans hτ.1
  have h₂ : τ ≤ t := hτ.2.trans ((div_le_div_of_nonneg_right
    (by linarith [m₀.age]) m₀.step.le).trans m₀.flight.left.le)
  have hh := (m₀.flight.rise.restrict h₁ m₀.flight.exit.2.le h₂).change
  rw [Function.comp_apply,Function.comp_apply,← hτ',show aMean (Y t) = p.ρ from
    m₀.flight.first.2.1] at hh
  exact hh.inverse

theorem six : 6*a ∈ Icc (5*a) T := by
  have := m₀.age
  exact ⟨by linarith,by linarith [m₀.branch.last]⟩

theorem red_change : TimeChange (6*a/e) (T/e) (aMean (Z (6*a))) (aMean (Z T))
    (aMean ∘ retime e Z) := by
  have he := m₀.step
  have hT := div_le_div_of_nonneg_right m₀.six.2 he.le
  have hi : e*(T/e) ≤ T := (mul_div_cancel₀ _ he.ne').le
  have hj : 0 ≤ 6*a/e := div_nonneg (by linarith [m₀.age]) he.le
  have hk (s) (hs : s ∈ Icc (6*a/e) (T/e)) : e*s ∈ Icc (2*a) T :=
    Icc_subset_Icc_left (by linarith [m₀.age]) (age_retime he hi hs)
  refine ⟨hT,aMeanCL.continuous.comp_continuousOn
    ((m₀.branch.retimed_cont he hi).mono (Icc_subset_Icc_left hj)),
    fun _ hs _ ht hh => m₀.branch.strictly (hk _ hs) (hk _ ht)
      (mul_lt_mul_of_pos_left hh he),?_,?_⟩ <;>
    simp only [Function.comp_apply,retime,mul_div_cancel₀ _ he.ne']

theorem inwards (hδ : A*delay p e ≤ z.c*a) :
    ∃ τ ∈ Icc (5*a/e) (7*a/e), ∃ ψ,
      TimeChange (aMean (Z (6*a))) p.ρ τ t ψ ∧
      (∀ v ∈ Icc (aMean (Z (6*a))) p.ρ, aMean (Y (ψ v)) = v) ∧
      ∃ φ, TimeChange 0 (T/e) 0 (ψ (aMean (Z T))) φ ∧
        ∀ s ∈ Icc 0 (T/e), ‖Y (φ s)-Z (e*s)‖ ≤ z.arcPrice A c*delay p e := by
  obtain ⟨τ,hτ,hx,ω₁,hω,hh⟩ := m₀.join hδ
  obtain ⟨ψ,hψ,hv⟩ := m₀.inverse_mean hτ hx
  have h₁ := m₀.red_change
  have h₂ := hψ.restrict (left_mem_Icc.mpr hψ.order) ⟨h₁.order',m₀.branch.end_below.le⟩
  rw [hψ.left] at h₂
  obtain ⟨φ,hφ,hl,hr⟩ := hω.splice (h₁.comp h₂)
  refine ⟨τ,hτ,ψ,hψ,hv,φ,hφ,fun s hs => ?_⟩
  rcases le_total s (6*a/e) with h|h
  · have hi : s ∈ Icc 0 (6*a/e) := ⟨hs.1,h⟩
    rw [hl hi]; exact hh _ hi
  have hi : s ∈ Icc (6*a/e) (T/e) := ⟨h,hs.2⟩
  have ht : e*s ∈ Icc (5*a) T := Icc_subset_Icc_left m₀.six.1
    (age_retime m₀.step (mul_div_cancel₀ _ m₀.step.ne').le hi)
  have ht₀ := m₀.branch.later (m₀.after_two ht)
  have hk := Icc_subset_Icc_right m₀.branch.end_below.le (h₁.maps hi)
  rw [hr hi]
  refine (m₀.paired (Icc_subset_Icc hτ.1 m₀.flight.exit.2.le (hψ.maps hk)) ht
    (w := Z (e*s)) ⟨rfl,m₀.branch.attached ht₀,m₀.branch.exact_clock ht₀⟩ (hv _ hk)).trans ?_
  exact mul_le_mul_of_nonneg_right m₀.prices.2.2 m₀.positive.le

end CoupledRun

end FoldManifolds

