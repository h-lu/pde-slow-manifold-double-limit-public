module
public import Solution.Composition.Direction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation inside the Fourier integral and the two multiplication operators
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K C b e : ℝ} {F : Scalar} {l : ℕ} {x : E}
  (hh : 1/2 < p.h) (hL : 0 < p.L)

def compositionD (hh : 1/2 < p.h) (hL : 0 < p.L) (F : Scalar) (e : ℝ) (x : E) : E →L[ℝ] X :=
  (productCL hh hL (composeX p (partialScalar F eU) e x)) ∘L fastCL +
  (productCL hh hL (composeX p (partialScalar F eV) e x)) ∘L slowCL

theorem compositionD_apply (v : E) :
    compositionD hh hL F e x v =
      mulX p (composeX p (partialScalar F eU) e x) v.fst +
      mulX p (composeX p (partialScalar F eV) e x) v.snd := rfl

variable (ha : AlgebraBound p K) (hf : ScalarBudget (l+1) b C F)
include hh hL ha hf

theorem mode_deriv (a v : E) (t : ℝ) (hx : a + t • v ∈ fieldRegion K b e) (j : ℕ) :
    HasDerivAt (fun r : ℝ => mode p F e (a + r • v) j)
      ((q p j)^(p.h/2)*scalarMode p (dAtField p F e (a + t • v) v) j) t := by
  let g := fun r : ℝ => a + r • v
  have hu : {r | g r ∈ fieldRegion K b e} ∈ 𝓝 t :=
    ((show Continuous g by unfold g; fun_prop).continuousAt)
      ((fieldRegion_open _ _ _).mem_nhds hx)
  let m := volume.restrict (Ioc (-p.L/2) (p.L/2))
  let f := fun r s => atField p F e (g r) s * basis p j s
  let d := fun r s => dAtField p F e (g r) v s * basis p j s
  have hc (r : ℝ) (hr : g r ∈ fieldRegion K b e) : Continuous (f r) :=
    ((fieldRegion_box hr).continuous ha hh hL hf).fun_mul (continuous_basis p j)
  have hd : Continuous (d t) :=
    (dAtField_continuous hh hL ha hf (fieldRegion_box hx) v).fun_mul (continuous_basis p j)
  have hi : Integrable (f t) m := ((hc t hx).intervalIntegrable _ _).1
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => (K*‖v.fst‖*C+K*‖v.snd‖*C)*2)
    (F := f) (F' := d) hu
    (show ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (f r) m from by
      filter_upwards [hu] with r hr using (hc r hr).aestronglyMeasurable) hi
    hd.aestronglyMeasurable (Eventually.of_forall (fun s r hr => by
      rw [Real.norm_eq_abs,abs_mul]
      have hb := dAtField_bound ha hf (fieldRegion_box hr) v s
      exact mul_le_mul hb (abs_basis_le p j s) (abs_nonneg _) ((abs_nonneg _).trans hb)))
    (integrableOn_const (by simp)) (Eventually.of_forall (fun s r hr =>
      (atField_deriv hh hL ha hf a v s r (fieldRegion_box hr)).mul_const _))
  simp only [mode,scalarMode,integralX,intervalIntegral.integral_of_le (spatial_le p hL)]
  exact (H.2.div_const _).const_mul _

theorem compositionD_mode (hl : p.h ≤ l) (hx : FieldBox K b e x) (v : E) (j : ℕ) :
    compositionD hh hL F e x v j =
      (q p j)^(p.h/2)*scalarMode p (dAtField p F e x v) j := by
  have h (d : BoxPoint) (hd : ‖d‖ = 1) (u : X) :
      Continuous (fun s => field p u s * atField p (partialScalar F d) e x s) :=
    (continuous_field p hh hL _).fun_mul (hx.continuous ha hh hL (hf.partial hd))
  rw [compositionD_apply,lp.coeFn_add,Pi.add_apply,
    mulX_comm p _ v.fst,mulX_comm p _ v.snd,← hx.insert hh hL ha (hf.partial norm_eU) hl,
    ← hx.insert hh hL ha (hf.partial norm_eV) hl,← mul_add]
  exact congrArg (_ * ·) (analysisRow_add hL (h eU norm_eU v.fst).continuousOn
    (h eV norm_eV v.snd).continuousOn j (continuous_basis p j)).symm

theorem composition_lines (hl : p.h ≤ l) (e : ℝ) :
    LineDerivOn (composeX p F e) (compositionD hh hL F e) (fieldRegion K b e) := by
  intro a v t ht j
  rw [compositionD_mode hh hL ha hf hl (fieldRegion_box ht)]
  apply (mode_deriv hh hL ha hf a v t ht j).congr_of_eventuallyEq
  have hu : {r : ℝ | a + r • v ∈ fieldRegion K b e} ∈ 𝓝 t :=
    (show Continuous fun r : ℝ => a + r • v by fun_prop).continuousAt
      ((fieldRegion_open _ _ _).mem_nhds ht)
  filter_upwards [hu] with r hr
  exact pack_apply ((fieldRegion_box hr).mode_bound hh hL ha hf.restrict hl le_rfl).1 _


end FoldManifolds
