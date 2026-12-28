module
public import Solution.Passage.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of the positive velocity up to the first exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V c e η l t u : ℝ} {L K : NNReal} {y : ℝ → ℝ}

theorem right_invariance {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc 0 u)) (hg : ContinuousOn g (Icc 0 u))
    (ha : a ≤ f 0) (hb : b ≤ g 0)
    (hd : ∀ t ∈ Ico 0 u, a ≤ f t → b ≤ g t → (∀ᶠ s in 𝓝[>] t, f t < f s) ∧
      (g t = b → ∀ᶠ s in 𝓝[>] t, g t < g s)) :
    ∀ t ∈ Icc 0 u, a ≤ f t ∧ b ≤ g t := by
  let S := {t | a ≤ f t ∧ b ≤ g t}
  have hc : IsClosed (S ∩ Icc 0 u) := by
    have h₁ := isClosed_Icc.isClosed_le (continuousOn_const (c := a)) hf
    have h₂ := isClosed_Icc.isClosed_le (continuousOn_const (c := b)) hg
    convert h₁.inter h₂ using 1
    ext s
    simp only [S,mem_inter_iff,mem_ofPred_eq]; tauto
  refine fun _ ht => hc.Icc_subset_of_forall_exists_gt ⟨ha,hb⟩ ?_ ht
  rintro t ⟨⟨h₁,h₂⟩,ht⟩ z hz
  obtain ⟨h₃,h₄⟩ := hd t ht h₁ h₂
  have hv : ∀ᶠ s in 𝓝[>] t, b ≤ g s := by
    rcases h₂.eq_or_lt with h|h
    · exact (h₄ h.symm).mono fun _ he => h.le.trans he.le
    · have hh := (hg t (Ico_subset_Icc_self ht)).eventually (lt_mem_nhds h)
      have hu : Icc 0 u ∈ 𝓝[>] t := mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)
      exact (hh.filter_mono (nhdsWithin_le_of_mem hu)).mono (fun _ hs => hs.le)
  obtain ⟨s,hf',hg',hs⟩ := (h₃.and (hv.and
    (show ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t z from Ioc_mem_nhdsGT hz))).exists
  exact ⟨s,⟨h₁.trans hf'.le,hg'⟩,hs⟩

theorem ScalarControl.increasing (h : ScalarControl p A V c η L K) (he : e ∈ Ioc 0 η)
    (hy : BlockOrbit p A V e l y) (ha : |y 0| < A) (hr : entryRoot p e (y 0))
    (hu : u ≤ testEnd p e) (hs : ∀ t ∈ Icc 0 u, y t < A) :
    ∀ t ∈ Icc 0 u, y 0 ≤ y t ∧ e*c ≤ blockSpeed p A V e y t := by
  have hI : Icc 0 u ⊆ Icc l (testEnd p e) := Icc_subset_Icc hy.left.2 hu
  have he' : e ∈ Icc (-η) η := ⟨by linarith [he.1,h.small],he.2⟩
  have hv : p.b ∈ Icc (-V) V := abs_le.mp (by rw [abs_of_pos h.sections.1]; exact h.vertical.le)
  apply right_invariance (hy.cont.mono hI) ((h.block_cont he' hy).mono hI) le_rfl
  · simp only [blockSpeed,blockForce,clock,mul_zero,sub_zero,truncateAt_eq hv,
      truncateAt_eq (abs_le.mp ha.le),hr.2,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.slope.2.le he.1.le
  intro t ht h₁ h₂
  have ht' := Ico_subset_Icc_self ht
  have hx := hI ht'
  exact ⟨hasDeriv_pos_right (hy.ode t hx) ((mul_pos he.1 h.slope.1).trans_le h₂),
    h.speed_positive he hy ⟨ht.1,hx.2⟩
      (abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le h₁,hs _ ht'⟩)⟩


end FoldManifolds

