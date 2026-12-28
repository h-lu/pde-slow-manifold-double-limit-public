module
public import Solution.Cone.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform vertical transversality near the reference clock
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

theorem SectionBox.ideal_down (q : SectionBox p A V L B) (hr : Admissible p.R)
    (ha : |a| ≤ A) : fv p.R (a,idealClock B a,0) < 0 := by
  have hv := (q.box _ (q.scalar.ideal_mem ha)).1
  have hh := (q.box _ (abs_le.mp ha)).2.2.2 _ (abs_le.mp hv.le)
  change fv p.R (a,B (min a 0),0) < 0
  rw [← (hasDerivAt_fast_v hh.1).deriv]
  apply hh.2.2.2.2
  rcases le_total a 0 with h|h
  · left; rw [min_eq_left h]
  · right; exact ⟨h,by rw [min_eq_right h,(q.scalar.bottom hr).1]⟩

theorem SectionBox.vertical_sign (q : SectionBox p A V L B) (hr : Admissible p.R) :
    ∃ δ > 0, ∀ a, |a| ≤ A → ∀ v, |v| ≤ p.b → |v-idealClock B a| ≤ δ →
      fv p.R (a,v,0) ≤ -(4*δ) := by
  let U := Icc (-A) A ×ˢ Icc (-p.b) p.b
  let f := fun z : ℝ × ℝ => max |z.2-idealClock B z.1| (-fv p.R (z.1,z.2,0))
  have hc : ContinuousOn f U := by
    intro z hz
    have h₁ := q.scalar.ideal_cont (abs_le.mpr hz.1)
    have h₂ := q.original (abs_le.mpr hz.1) ((abs_le.mpr hz.2).trans q.vertical.le)
    have h₃ := (h₂.1.continuousAt_fderiv (by simp)).comp
      (f := fun z : ℝ × ℝ => (z.1,z.2,(0:ℝ))) (by fun_prop)
    exact ((continuousAt_snd.sub (h₁.comp continuousAt_fst)).abs.sup
      (h₃.clm_apply (continuousAt_const (y := eV))).neg).continuousWithinAt
  obtain ⟨D,hD,hh⟩ := compact_positive (isCompact_Icc.prod isCompact_Icc) hc (fun z hz => by
    rcases eq_or_ne z.2 (idealClock B z.1) with he|he
    · exact (neg_pos.mpr (he.symm ▸ q.ideal_down hr (abs_le.mpr hz.1) :
        fv p.R (z.1,z.2,0) < 0)).trans_le (le_max_right _ _)
    exact (abs_pos.mpr (sub_ne_zero.mpr he)).trans_le (le_max_left _ _))
  refine ⟨D/4,by positivity,fun a ha v hv he => ?_⟩
  have hz := hh (a,v) ⟨abs_le.mp ha,abs_le.mp hv⟩
  dsimp only [f] at hz
  rcases le_max_iff.mp hz with h|h <;> linarith

structure ClockRegion (p : Data) (A L δ : ℝ) (B : ℝ → ℝ) : Prop where
  positive : 0 < δ
  rate : 0 < L
  gap : 5*L < μ p 1
  slope : ∀ a, |a| ≤ A → ∀ v, |v| ≤ p.b → |fu p.R (a,v,0)| ≤ L
  down : ∀ a, |a| ≤ A → ∀ v, |v| ≤ p.b → |v-idealClock B a| ≤ δ →
      fv p.R (a,v,0) ≤ -(4*δ)

theorem SectionBox.clock_region (q : SectionBox p A V L B) (hr : Admissible p.R) :
    ∃ δ, ClockRegion p A L δ B := by
  obtain ⟨δ,hδ,hg⟩ := q.vertical_sign hr
  exact ⟨δ,hδ,q.rate,q.gap,fun _ ha _ hv => (q.slope ha (hv.trans q.vertical.le)).le,hg⟩

end FoldManifolds

