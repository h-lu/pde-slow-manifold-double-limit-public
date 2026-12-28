module
public import Solution.Tangent.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise scores, physical balls and level suprema
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B : Col} {η : ℝ}

theorem drel_bounds (S T : Inv) : drel S T ∈ Icc 0 2 := by
  unfold drel
  have h : 0 ≤ max ‖S‖ ‖T‖ := by positivity
  refine ⟨by positivity,?_⟩
  rcases h.eq_or_lt with hz|hp
  · rw [← hz, div_zero]; norm_num
  · rw [div_le_iff₀ hp]
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))

theorem score_nonneg (A B : Col) (i : Test) : 0 ≤ score A B i := by
  cases i with
  | gap => exact norm_nonneg _
  | relative => exact (drel_bounds _ _).1

theorem Split.score_le (h : Split A) (h' : Split B) (i : Test) : score A B i ≤ 2 := by
  cases i with
  | gap => exact (h.gap_le_one h').trans (by norm_num)
  | relative => exact (drel_bounds _ _).2

theorem Split.score_stable (h : Split A) (h' : Split B) (hη : 0 ≤ η) (hu : η ≤ 1/2)
    (hB : ∀ v, ‖A v - B v‖ ≤ η*‖B v‖) (i : Test) : score A B i ≤ 3*η := by
  cases i with
  | gap => exact (h.relative_gap h' hη hu hB).trans (by linarith)
  | relative =>
    have hp : 0 < max ‖dagger A‖ ‖dagger B‖ :=
      (norm_pos_iff.mpr h.2.1).trans_le (le_max_left _ _)
    exact (div_le_iff₀ hp).mpr ((h.relative_inverse h' hη hu hB).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))

variable {p : Data} {S : Family} {m : Frame} {n : ℕ} {i : Test}
  {e α R R' : ℝ} {w : W} {V U₀ : Set W}

theorem Physical.split (h : Physical p n m) (hw : ‖w‖ ≤ p.r/4) (ha : α ∈ Icc 0 p.ρ) :
    Split (columns n m w α) :=
  (h w hw α ha).2.2.2.2.2.2.2.1

theorem scores_of_physical (h : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, Physical p n (S.m e n)) :
    ScoreBounds p S := by
  intro e he n α ha w hw
  have h₁ := (h e he n).split hw ha
  have h₂ := (h e he pde).split hw ha
  exact ⟨⟨norm_nonneg _,h₁.gap_le_one h₂⟩,drel_bounds _ _⟩

theorem discrepancy_nonneg (S : Family) (i : Test) (e : ℝ) (n : ℕ) (α : ℝ) (w : W) :
    0 ≤ discrepancy S i e n α w := score_nonneg _ _ _

theorem worst_nonneg (S : Family) (i : Test) (e : ℝ) (n : ℕ) (α : ℝ) (V : Set W) :
    0 ≤ worst S i e n α V := by
  apply Real.sSup_nonneg
  rintro _ ⟨w,_,rfl⟩
  exact discrepancy_nonneg _ _ _ _ _ _

theorem worst_le (hη : 0 ≤ η) (h : ∀ w ∈ V, discrepancy S i e n α w ≤ η) :
    worst S i e n α V ≤ η := by
  refine Real.sSup_le ?_ hη
  rintro _ ⟨w,hw,rfl⟩
  exact h _ hw

theorem Z_nonneg (S : Family) (i : Test) (e : ℝ) (n : ℕ) (α R : ℝ) :
    0 ≤ Z S i e n α R := worst_nonneg _ _ _ _ _ _

theorem allLevels_nonneg (p : Data) (S : Family) (i : Test) (e : ℝ) (n : ℕ) (R : ℝ) :
    0 ≤ allLevels p S i e n R := by
  apply Real.sSup_nonneg
  rintro _ ⟨α,_,rfl⟩
  exact Z_nonneg _ _ _ _ _ _

namespace ScoreBounds
variable (h : ScoreBounds p S) (he : e ∈ Ioc 0 S.ε₀)
include h he

theorem worst_gap_le (ha : α ∈ Icc 0 p.ρ) (hV : V ⊆ closedBall 0 (p.r/4)) :
    worst S .gap e n α V ≤ 1 :=
  worst_le zero_le_one (fun _ hw => (h _ he n _ ha _ (mem_closedBall_zero_iff.mp (hV hw))).1.2)

theorem upper (ha : α ∈ Icc 0 p.ρ) (hw : ‖w‖ ≤ p.r/4) :
    discrepancy S i e n α w ≤ 2 := by
  have h' := h _ he n _ ha w hw
  cases i with
  | gap => exact h'.1.2.trans (by norm_num)
  | relative => exact h'.2.2

theorem le_worst (ha : α ∈ Icc 0 p.ρ) (hV : V ⊆ closedBall 0 (p.r/4)) (hw : w ∈ V) :
    discrepancy S i e n α w ≤ worst S i e n α V := by
  refine le_csSup ⟨2,?_⟩ (mem_image_of_mem _ hw)
  rintro _ ⟨z,hz,rfl⟩
  exact h.upper he ha (mem_closedBall_zero_iff.mp (hV hz))

theorem worst_mono (ha : α ∈ Icc 0 p.ρ) (hu : U₀ ⊆ V)
    (hv : V ⊆ closedBall 0 (p.r/4)) : worst S i e n α U₀ ≤ worst S i e n α V :=
  worst_le (worst_nonneg _ _ _ _ _ _) fun _ hw => h.le_worst he ha hv (hu hw)

theorem Z_mono (ha : α ∈ Icc 0 p.ρ) (h₁ : R' ≤ R)
    (h₂ : R ≤ p.r/4) : Z S i e n α R' ≤ Z S i e n α R :=
  h.worst_mono he ha (closedBall_subset_closedBall h₁) (closedBall_subset_closedBall h₂)

theorem Z_le_two (ha : α ∈ Icc 0 p.ρ) (hR : R ≤ p.r/4) : Z S i e n α R ≤ 2 :=
  worst_le (by norm_num) fun _ hw => h.upper he ha ((mem_closedBall_zero_iff.mp hw).trans hR)

theorem Z_le_all (ha : α ∈ Icc 0 p.ρ) (hR : R ≤ p.r/4) :
    Z S i e n α R ≤ allLevels p S i e n R := by
  refine le_csSup ⟨2,?_⟩ (mem_image_of_mem _ ha)
  rintro _ ⟨t,ht,rfl⟩
  exact h.Z_le_two he ht hR

theorem levels_mono (h₁ : R' ≤ R) (h₂ : R ≤ p.r/4) :
    allLevels p S i e n R' ≤ allLevels p S i e n R := by
  refine Real.sSup_le ?_ (allLevels_nonneg _ _ _ _ _ _)
  rintro _ ⟨α,ha,rfl⟩
  exact (h.Z_mono he ha h₁ h₂).trans (h.Z_le_all he ha h₂)

theorem levels_le_sum (hR : R ≤ p.r/4) :
    allLevels p S i e n R ≤ sSup ((fun α => Z S .gap e n α R +
      Z S .relative e n α R) '' Icc 0 p.ρ) := by
  have hb : BddAbove ((fun α => Z S .gap e n α R + Z S .relative e n α R) '' Icc 0 p.ρ) := by
    refine ⟨2+2,?_⟩
    rintro _ ⟨α,ha,rfl⟩
    exact add_le_add (h.Z_le_two he ha hR) (h.Z_le_two he ha hR)
  apply Real.sSup_le
  · rintro _ ⟨α,ha,rfl⟩
    refine le_trans ?_ (le_csSup hb (mem_image_of_mem _ ha))
    cases i
    · exact le_add_of_nonneg_right (Z_nonneg _ _ _ _ _ _)
    · exact le_add_of_nonneg_left (Z_nonneg _ _ _ _ _ _)
  · apply Real.sSup_nonneg
    rintro _ ⟨α,_,rfl⟩
    exact add_nonneg (Z_nonneg _ _ _ _ _ _) (Z_nonneg _ _ _ _ _ _)

end ScoreBounds

end FoldManifolds

