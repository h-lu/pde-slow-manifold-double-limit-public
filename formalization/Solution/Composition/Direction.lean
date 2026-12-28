module
public import Solution.Composition.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional derivatives of the physical reaction on an open set of fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K C b e : ℝ} {F : Scalar} {l : ℕ} {x : E}

def fieldRegion (K b e : ℝ) : Set E :=
  {y | K*‖y.fst‖ < b ∧ K*‖y.snd‖ < b ∧ |e| ≤ b}

theorem fieldRegion_open (K b e : ℝ) : IsOpen (fieldRegion K b e) := by
  have h₁ := isOpen_lt (fastCL.continuous.norm.const_mul K) (continuous_const (y := b))
  have h₂ := isOpen_lt (slowCL.continuous.norm.const_mul K) (continuous_const (y := b))
  exact h₁.inter (h₂.inter isOpen_const)

theorem fieldRegion_box (hx : x ∈ fieldRegion K b e) : FieldBox K b e x :=
  ⟨hx.1.le,hx.2.1.le,hx.2.2⟩

theorem fieldRegion_convex (hK : 0 ≤ K) (b e : ℝ) : Convex ℝ (fieldRegion K b e) := by
  have ht (T : E →L[ℝ] X) : Convex ℝ {x | K*‖T x‖ < b} := by
    simpa using (((convexOn_norm (convex_univ (𝕜 := ℝ) (E := X))).comp_linearMap
      T.toLinearMap).smul hK).convex_lt b
  intro x hx y hy a c ha hc hac
  exact ⟨ht fastCL hx.1 hy.1 ha hc hac,ht slowCL hx.2.1 hy.2.1 ha hc hac,hx.2.2⟩

theorem fieldRegion_size (hK : 1 ≤ K) (hx : x ∈ fieldRegion K b e) :
    ‖x‖^2 ≤ 2*b^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hx₁ := (le_mul_of_one_le_left (norm_nonneg _) hK).trans hx.1.le
  have hx₂ := (le_mul_of_one_le_left (norm_nonneg _) hK).trans hx.2.1.le
  simpa only [two_mul] using add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) hx₂ 2)

def dAtField (p : Data) (F : Scalar) (e : ℝ) (x v : E) (s : ℝ) :=
  field p v.fst s * atField p (partialScalar F eU) e x s +
    field p v.snd s * atField p (partialScalar F eV) e x s

theorem dAtField_eq (p : Data) (F : Scalar) (e : ℝ) (x v : E) (s : ℝ) :
    dAtField p F e x v s = fderiv ℝ F (values p e x s) (values p 0 v s) := by
  have he : values p 0 v s = field p v.fst s • eU + field p v.snd s • eV := by
    simp [values,eU,eV,Prod.smul_mk,Prod.mk_add_mk]
  rw [he,map_add,map_smul,map_smul]
  rfl

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
  (hf : ScalarBudget (l+1) b C F)
include hh hL

theorem values_deriv (e : ℝ) (x v : E) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => values p e (x + r • v) s) (values p 0 v s) t := by
  have hu (u w : X) : HasDerivAt (fun r : ℝ => field p (u + r • w) s) (field p w s) t := by
    simp only [field_add p hh hL,field_smul p hh hL]
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (field p w s)).const_add (field p u s)
  exact (hu x.fst v.fst).prodMk ((hu x.snd v.snd).prodMk (hasDerivAt_const t e))

include ha hf

theorem atField_deriv (a v : E) (s t : ℝ) (hx : FieldBox K b e (a + t • v)) :
    HasDerivAt (fun r : ℝ => atField p F e (a + r • v) s)
      (dAtField p F e (a+t • v) v s) t := by
  rw [dAtField_eq]
  exact ((hf.2 _ (hx.mem ha s)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (values_deriv hh hL e a v s t)

theorem dAtField_continuous (hx : FieldBox K b e x) (v : E) :
    Continuous (dAtField p F e x v) :=
  ((continuous_field p hh hL _).mul (hx.continuous ha hh hL (hf.partial norm_eU))).add
    ((continuous_field p hh hL _).mul (hx.continuous ha hh hL (hf.partial norm_eV)))

omit hh hL in
theorem dAtField_bound (hx : FieldBox K b e x) (v : E) (s : ℝ) :
    |dAtField p F e x v s| ≤ K*‖v.fst‖*C + K*‖v.snd‖*C := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (ha.2.1 _ _) ((hf.partial norm_eU).value (hx.mem ha s))
      (abs_nonneg _) ((abs_nonneg _).trans (ha.2.1 _ s))
  · rw [abs_mul]
    exact mul_le_mul (ha.2.1 _ _) ((hf.partial norm_eV).value (hx.mem ha s))
      (abs_nonneg _) ((abs_nonneg _).trans (ha.2.1 _ s))


end FoldManifolds
