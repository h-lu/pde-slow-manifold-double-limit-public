module
public import Solution.Frozen.Composition
public import Solution.Frozen.Saturation
public import Solution.Transport.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth scalar extensions on arbitrary bounded sets of fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K b e A V : ℝ} {F : Scalar} {x : E} {k : ℕ}

theorem pack_field (x : X) : pack (fun i => x i) = x :=
  eq_of_coords fun j => pack_apply x.property j

theorem scalar_global_budget (h : ContDiff ℝ ∞ F) (hb : 0 < b) (k : ℕ) :
    ∃ C, ScalarBudget k b C F := by
  have hh : SmoothOnBox ⟨F,0⟩ b := fun _ _ => ⟨h.contDiffAt,contDiffAt_const⟩
  obtain ⟨C,hC⟩ := hh.budget hb k
  exact ⟨C,hC.scalar.1⟩

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem composeX_flat (F : Scalar) (e a v : ℝ) :
    composeX p F e (pt (flat a) (flat v)) = flat (F (a,v,e)) := by
  rw [composeX,funext (mode_flat hh hL F e a v)]
  exact pack_field _

theorem mulX_flat (a : ℝ) (v : X) : mulX p (flat a) v = a • v := by
  have he := (scale_of_order_length p hh hL).2.1 (a • v)
  simp only [mode,atField,pt_fst,field_smul p hh hL] at he
  have h : mode p (fun x => x.1*x.2.1) 0 (pt (flat a) v) = fun j => (a • v : X) j := by
    funext j
    simpa only [mode,atField,pt_fst,pt_snd,field_flat] using he j
  rw [mulX,h]; exact pack_field _

theorem compositionD_flat (F : Scalar) (e a v : ℝ) (y : E) :
    compositionD hh hL F e (pt (flat a) (flat v)) y =
      partialScalar F eU (a,v,e) • y.fst + partialScalar F eV (a,v,e) • y.snd := by
  rw [compositionD_apply,composeX_flat hh hL,composeX_flat hh hL,mulX_flat hh hL,mulX_flat hh hL]

variable (ha : AlgebraBound p K) (hf : ContDiff ℝ ∞ F)
include ha hf

theorem composeX_global_bounds (hb : 0 < b) (e : ℝ) (k : ℕ) :
    ∃ M, JetBounds (fieldRegion K b e) k M (composeX p F e) := by
  obtain ⟨l,hl⟩ := exists_nat_gt p.h
  obtain ⟨C,hC⟩ := scalar_global_budget hf hb (l+1+k)
  let m := fun i : ℕ => (2*productScale p)^i * compositionBound p b C l
  obtain ⟨M,hM⟩ := ((finite_Iic k).image m).bddAbove
  refine ⟨max 0 M,le_max_left _ _,fun x hx => (composeX_smooth hh hL ha hl.le hC hx).1,
    fun x hx i hi => ?_⟩
  exact (composeX_smooth hh hL ha hl.le (hC.mono (by omega : l+1+i ≤ _)) hx).2.trans
    ((hM (mem_image_of_mem m (mem_Iic.mpr hi))).trans (le_max_right _ _))

theorem composeX_global (e : ℝ) (x : E) :
    Memℓp (mode p F e x) 2 ∧ HasFDerivAt (composeX p F e) (compositionD hh hL F e x) x := by
  let b := max (K*‖x.fst‖) (K*‖x.snd‖) + |e| + 1
  have hK := zero_lt_one.trans_le ha.1
  have hh' := le_max_left (K*‖x.fst‖) (K*‖x.snd‖)
  have hg := le_max_right (K*‖x.fst‖) (K*‖x.snd‖)
  have hn : 0 ≤ K*‖x.fst‖ := by positivity
  have hb : 0 < b := by unfold b; linarith [abs_nonneg e]
  have hx : x ∈ fieldRegion K b e := by
    unfold b
    exact ⟨by linarith [abs_nonneg e],by linarith [abs_nonneg e],by linarith⟩
  obtain ⟨l,hl⟩ := exists_nat_gt p.h
  obtain ⟨C,hC⟩ := scalar_global_budget hf hb (l+2)
  exact ⟨((fieldRegion_box hx).mode_bound hh hL ha (hC.mono (by omega : l ≤ _)) hl.le le_rfl).1,
    composeX_hasFDerivAt hh hL ha hl.le hC hx⟩

end FoldManifolds

