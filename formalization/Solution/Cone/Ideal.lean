module
public import Solution.Cone.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The reference clock on the incoming and outgoing sides of the fold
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

def idealClock (B : ℝ → ℝ) (a : ℝ) := B (min a 0)

structure IdealSigns (p : Data) (A δ c : ℝ) (B : ℝ → ℝ) : Prop where
  pos : 0 < c
  upper : ∀ a ∈ Icc (-A) 0, ∀ v, |v| ≤ p.b → idealClock B a + δ ≤ v →
    p.R.f (a,v,0) ≤ -(2*c)
  lower : ∀ a, |a| ≤ A → ∀ v, |v| ≤ p.b → v + δ ≤ idealClock B a →
    2*c ≤ p.R.f (a,v,0)

namespace ScalarSections
variable (q : ScalarSections p A V B)
include q

theorem ideal_mem (ha : |a| ≤ A) : min a 0 ∈ Icc (-A) A :=
  ⟨le_min (abs_le.mp ha).1 (neg_nonpos.mpr q.horizontal_pos.le),
    (min_le_left _ _).trans (abs_le.mp ha).2⟩

theorem ideal_cont (ha : |a| ≤ A) : ContinuousAt (idealClock B) a :=
  (q.graph _ (q.ideal_mem ha)).2.1.continuousAt.comp (f := fun a => min a 0) (by fun_prop)

theorem ideal_antitone (hr : Admissible p.R) :
    AntitoneOn (idealClock B) (Icc (-A) A) := by
  intro x hx y _ hxy
  have hi := q.ideal_mem (abs_le.mpr hx)
  have hl := min_le_min_right (0:ℝ) hxy
  unfold idealClock
  rcases hl.eq_or_lt with h|h
  · rw [h]
  rcases (min_le_right y (0:ℝ)).eq_or_lt with h'|h'
  · rw [h',(q.bottom hr).1]; exact q.nonneg hr hi
  exact (q.strict_left hr hi h h').le

theorem ideal_le (hr : Admissible p.R) (ha : |a| ≤ A) : idealClock B a ≤ B a := by
  rcases le_total a 0 with h|h
  · rw [idealClock,min_eq_left h]
  rw [idealClock,min_eq_right h,(q.bottom hr).1]
  exact q.nonneg hr (abs_le.mp ha)

theorem ideal_root : idealClock B (ub p) = p.b := by
  rw [idealClock,min_eq_left q.sections.negative.le,q.left_root]

theorem ideal_signs (hr : Admissible p.R) (hd : 0 < δ) :
    ∃ c, IdealSigns p A δ c B := by
  let U := Icc (-A) A ×ˢ Icc (-p.b) p.b
  have hi : Icc (-p.b) p.b ⊆ Icc (-V) V := Icc_subset_Icc (neg_le_neg q.vertical.le) q.vertical.le
  have hc : ContinuousOn (fun z : ℝ × ℝ => p.R.f (z.1,z.2,0)) U := fun z hz =>
    (((q.graph _ hz.1).2.2.2 _ (hi hz.2)).1.continuousAt.comp
      (f := fun z : ℝ × ℝ => (z.1,z.2,(0:ℝ))) (by fun_prop)).continuousWithinAt
  have hB : ContinuousOn (fun z : ℝ × ℝ => idealClock B z.1) U := fun z hz =>
    ((q.ideal_cont (abs_le.mpr hz.1)).comp (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have hcom : IsCompact U := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c₁,hc₁,h₁⟩ := compact_positive hcom
    (hc.sup ((continuousOn_snd.add continuousOn_const).sub hB : ContinuousOn
      (fun z => z.2+δ-idealClock B z.1) U)) (fun z hz => by
      rcases lt_or_ge (idealClock B z.1) (z.2+δ) with h|h
      · exact (sub_pos.mpr h).trans_le (le_max_right _ _)
      exact (q.below hz.1 (hi hz.2) (lt_of_lt_of_le (by linarith)
        (q.ideal_le hr (abs_le.mpr hz.1)))).trans_le (le_max_left _ _))
  obtain ⟨c₂,hc₂,h₂⟩ := compact_positive hcom (hc.neg.sup
    (continuousOn_fst.sup ((hB.add continuousOn_const).sub continuousOn_snd :
      ContinuousOn (fun z => idealClock B z.1+δ-z.2) U))) (fun z hz => by
      rcases lt_or_ge 0 z.1 with h|h
      · exact h.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      rcases lt_or_ge z.2 (idealClock B z.1+δ) with h'|h'
      · exact (sub_pos.mpr h').trans_le ((le_max_right _ _).trans (le_max_right _ _))
      rw [idealClock,min_eq_left h] at h'
      exact (neg_pos.mpr (q.above hz.1 (hi hz.2) (by linarith))).trans_le (le_max_left _ _))
  refine ⟨min c₁ c₂/2,half_pos (lt_min hc₁ hc₂),fun a ha v hv ht => ?_,fun a ha v hv ht => ?_⟩
  · have hh := h₂ (a,v) ⟨⟨ha.1,ha.2.trans q.horizontal_pos.le⟩,abs_le.mp hv⟩
    simp only [Pi.neg_apply,le_max_iff,Pi.sub_apply,Pi.add_apply] at hh
    rcases hh with h|h|h <;> linarith [ha.2,min_le_right c₁ c₂]
  · have hh := h₁ (a,v) ⟨abs_le.mp ha,abs_le.mp hv⟩
    simp only [le_max_iff,Pi.sub_apply,Pi.add_apply] at hh
    rcases hh with h|h <;> linarith [min_le_left c₁ c₂]

end ScalarSections

end FoldManifolds
