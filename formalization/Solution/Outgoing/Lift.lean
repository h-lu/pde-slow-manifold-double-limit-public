module
public import Solution.Outgoing.Quadratic
public import Solution.Dynamics.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting the mean orbit to the original heat equations at zero parameter
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ}
namespace FrozenPlan
variable (d : FrozenPlan p K) {n : ℕ} {a v l t : ℝ} {z : W} {u : ℝ → ℝ}

def forcing (n : ℕ) (q : E) := pt (P n (composeX p d.R.f 0 q)) 0

theorem force_cont (n : ℕ) : Continuous (d.forcing n) := by
  have hc : Continuous (composeX p d.R.f 0) := continuous_iff_continuousAt.mpr fun q =>
    (composeX_global d.order d.length d.alg d.ext.fast 0 q).2.continuousAt
  exact pt_continuous ((projectionCL n).continuous.comp hc) continuous_const

theorem force_eq (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) :
    let q := d.point n (par a (vOf v z))
    source p n 0 q (d.forcing n q) := by
  have hx := slowPatch_label a (hv.trans_lt d.vroom) hz
  have hp := d.physical ha hv hz.le (d.graph_strict n hx).le
  refine ⟨d.graph_regular n ha hv hz,fun j => ?_⟩
  change P n (composeX p d.R.f 0 _) j = _ ∧ (0:X) j = _
  dsimp only [point,par_fst,par_snd]
  rw [P_apply,force,d.ext.fast_mode hp d.order d.length d.alg j,zero_mul]
  exact ⟨rfl,rfl⟩

theorem point_cont (n : ℕ) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) :
    Continuous (fun a => d.point n (par a (vOf v z))) :=
  pt_continuous (flatLI.continuous.add (continuous_iff_continuousAt.mpr
    (fun a => (d.graph_derivative n hv hz a).continuousAt))) continuous_const

theorem graph_ode (ha : |u t| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z)
    (hu : HasDerivAt u (d.speed n (par (u t) (vOf v z))) t) (j : ℕ) :
    let y := fun s => d.point n (par (u s) (vOf v z))
    HasDerivAt (fun s => (y s).fst j) (-μ p j*(y t).fst j + force p n 0 (y t) j) t := by
  dsimp only [point,pt_fst,par_fst,par_snd]
  cases j with
  | zero =>
    have he (s) : (flat (u s)+d.G n (par (u s) (vOf v z))) 0 = u s := by
      rw [lp.coeFn_add,Pi.add_apply,d.graph_mean n (slowPatch_label _ (hv.trans_lt d.vroom) hz)]
      simp
    simp only [he,μ_zero,neg_zero,zero_mul,zero_add,force,ite_eq_left (show keeps n 0 by unfold keeps pde; omega)]
    exact hu
  | succ j =>
    have hi := d.graph_invariant n ha hv hz (j+1) (Nat.succ_pos _)
    have hd := (coeffCL (j+1)).hasFDerivAt.comp_hasDerivAt (u t) (d.graph_derivative n hv hz _)
    have he := hd.comp t hu
    rw [← hd.deriv] at he
    dsimp only [Function.comp_def,coeffCL_apply] at he
    dsimp only [point,par_fst,par_snd] at hi
    simp only [lp.coeFn_add,Pi.add_apply,flat_apply,Nat.succ_ne_zero,ite_false,zero_add] at hi ⊢
    rw [hi]
    exact he

theorem lifted (hl : l ≤ 0) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z)
    (hc : clip n z = z) (ha : ∀ t ≤ 0, |u t| ≤ d.A)
    (hu : ∀ t ≤ 0, HasDerivAt u (d.speed n (par (u t) (vOf v z))) t) :
    Mild p n 0 l 0 (fun s => d.point n (par (u s) (vOf v z))) := by
  let y := fun s => d.point n (par (u s) (vOf v z))
  have hy : ContinuousOn y (Icc l 0) := (d.point_cont n hv hz).comp_continuousOn
    (HasDerivAt.continuousOn (fun t ht => hu t ht.2))
  have he (t) (ht : t ≤ 0) : source p n 0 (y t) (d.forcing n (y t)) :=
    d.force_eq n (ha _ ht) hv hz
  refine ⟨d.forcing n ∘ y,evolution_of_ode hl hy ((d.force_cont n).comp_continuousOn hy)
    (fun t _ => ?_) (fun t ht j => ?_),fun t ht => he t ht.2⟩
  · have hx := slowPatch_label (u t) (hv.trans_lt d.vroom) hz
    constructor
    · change P n (flat (u t)+_) = _
      rw [P_add,P_flat,d.graph_retained n hx]; rfl
    · change P n (flat v+FoldManifolds.ext z) = _
      rw [P_add,P_flat,← ext_clip,hc]; rfl
  · rw [Function.comp_apply,((he t ht.2.le).2 j).1,((he t ht.2.le).2 j).2]
    simp only [zero_mul,neg_zero,add_zero]
    exact ⟨d.graph_ode (ha _ ht.2.le) hv hz (hu _ ht.2.le) j,hasDerivAt_const _ _⟩

end FrozenPlan


end FoldManifolds
