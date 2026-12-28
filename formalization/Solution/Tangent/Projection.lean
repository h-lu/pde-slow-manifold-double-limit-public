module
public import Statement
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normal inverse and orthogonal range projection
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {A B : Col} {S T : Inv} {K : ℝ}

theorem LeftNormal.ne_zero (h : LeftNormal A S) : S ≠ 0 := by
  intro hs
  have h₀ := congrArg (fun z : D => z.fst) (h.1 (par 1 0))
  rw [hs] at h₀
  exact zero_ne_one (α := ℝ) h₀

theorem LeftNormal.split (h : LeftNormal A S) : Split A := by
  have hs : LeftNormal A (dagger A) := Classical.epsilon_spec (show ∃ T, LeftNormal A T from ⟨S,h⟩)
  exact ⟨hs,hs.ne_zero,(show Function.LeftInverse S A from h.1).injective,
    A.closedComplemented_range_of_leftInverse S h.1⟩

theorem LeftNormal.unique (h : LeftNormal A S) (h' : LeftNormal A T) : S = T := by
  have hi : Function.Injective A := (show Function.LeftInverse S A from h.1).injective
  ext w : 1
  apply hi
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have hu := h.2 w (S w - T w)
  have hv := h'.2 w (S w - T w)
  rw [map_sub, inner_sub_left] at hu hv
  rw [inner_sub_left]
  linarith

theorem split_of_closed_range (hi : Function.Injective A) (hc : IsClosed (Set.range A)) : Split A := by
  let V := A.range
  let : CompleteSpace V := hc.completeSpace_coe
  let e := A.equivRange hi hc
  let T : Inv := e.symm.toContinuousLinearMap.comp V.orthogonalProjectionOnto
  have he (v : D) : V.orthogonalProjectionOnto (A v) = e v :=
    V.orthogonalProjectionOnto_mem_subspace_eq_self (e v)
  have hd (w : E) : A (T w) = V.starProjection w :=
    congrArg Subtype.val (e.apply_symm_apply (V.orthogonalProjectionOnto w))
  apply LeftNormal.split (S := T)
  constructor
  · intro v
    change e.symm (V.orthogonalProjectionOnto (A v)) = v
    rw [he, e.symm_apply_apply]
  · intro w v
    rw [hd,real_inner_comm]
    exact V.sub_starProjection_mem_orthogonal w (A v) (A.mem_range_self v)

theorem split_of_bound (hk : 0 ≤ K) (h : ∀ v, ‖v‖ ≤ K * ‖A v‖) : Split A := by
  have ha := A.antilipschitz_of_bound (K := ⟨K,hk⟩) h
  exact split_of_closed_range ha.injective (ha.isClosed_range A.uniformContinuous)

theorem Split.left (h : Split A) (v : D) : dagger A (A v) = v := h.1.1 v

theorem Split.normal (h : Split A) (w : E) (v : D) : inner ℝ (w - proj A w) (A v) = 0 :=
  h.1.2 w v

theorem Split.range_proj (h : Split A) (v : D) : proj A (A v) = A v :=
  congrArg A (h.left v)

theorem Split.idem (h : Split A) (w : E) : proj A (proj A w) = proj A w :=
  h.range_proj (dagger A w)

theorem Split.pythagoras (h : Split A) (w : E) :
    ‖w-proj A w‖^2 + ‖proj A w‖^2 = ‖w‖^2 := by
  simp only [sq]
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    (w-proj A w) (proj A w) (h.normal w (dagger A w)), sub_add_cancel]

theorem Split.proj_le (h : Split A) (w : E) : ‖proj A w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by linarith [h.pythagoras w, sq_nonneg ‖w-proj A w‖]) (norm_nonneg _)

theorem Split.residual_le (h : Split A) (w : E) : ‖w-proj A w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by linarith [h.pythagoras w, sq_nonneg ‖proj A w‖]) (norm_nonneg _)

theorem Split.dagger_bound (h : Split A) (hk : 0 ≤ K) (hl : ∀ v, ‖v‖ ≤ K * ‖A v‖) :
    ‖dagger A‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro w
  exact (hl _).trans (mul_le_mul_of_nonneg_left (h.proj_le w) hk)

theorem Split.dagger_lower (h : Split A) (v : D) : ‖v‖ ≤ ‖dagger A‖ * ‖A v‖ := by
  simpa only [h.left] using (dagger A).le_opNorm (A v)

/-- For two orthogonal projections the difference has norm at most one,
including when the two ranges have different codimension. -/
theorem Split.gap_le_one (h : Split A) (h' : Split B) : ‖proj A - proj B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [sub_apply,one_mul]
  have hp : inner ℝ (w - proj A w) (proj A w) = 0 := h.normal w _
  have hq : inner ℝ (w - proj B w) (proj B w) = 0 := h'.normal w _
  rw [inner_sub_left] at hp hq
  have he : ‖proj A w - proj B w‖^2 + ‖w - proj A w - proj B w‖^2 = ‖w‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    rw [real_inner_comm w (proj A w),real_inner_comm w (proj B w)]
    linarith
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖w - proj A w - proj B w‖]) (norm_nonneg _)
