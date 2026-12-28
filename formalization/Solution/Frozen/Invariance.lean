module
public import Solution.Frozen.Exhaust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance on each retained or omitted mode and the strong Laplacian domain
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem par_hasDerivAt (a : ℝ) (v : W) :
    HasDerivAt (fun t => par t v) (par 1 0) a := by
  have hh := (parTime.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id' a)).add_const (par 0 v)
  simpa only [Function.comp_def,parTime_apply,par_add,add_zero,zero_add] using! hh

variable {p : Data} {K : ℝ}
namespace FrozenPlan

variable (d : FrozenPlan p K) {n : ℕ} {x : D} {a v : ℝ} {z : W} {w : X}

def point (n : ℕ) (x : D) := pt (flat x.fst+d.G n x) x.snd
def speed (n : ℕ) (x : D) := mode p p.R.f 0 (d.point n x) 0

theorem graph_derivative (n : ℕ) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) (a : ℝ) :
    HasDerivAt (fun t => d.G n (par t (vOf v z)))
      (fderiv ℝ (d.G n) (par a (vOf v z)) (par 1 0)) a :=
  ((d.graph_jets n).hasFDerivAt (slowPatch_label a (hv.trans_lt d.vroom) hz)).comp_hasDerivAt
    a (par_hasDerivAt _ _)

theorem graph_identity (n : ℕ) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) (a : ℝ) (j : ℕ) :
    let x := par a (vOf v z)
    let y := d.G n x
    let F₀ := d.phase n x.snd (a,y);
    -μ p j*y j + Q F₀.2 j =
      deriv (fun t => d.G n (par t x.snd) j) a * F₀.1 := by
  have hd := (coeffCL j).hasFDerivAt.comp_hasDerivAt a (d.graph_derivative n hv hz a)
  exact (d.forced n hv hz).invariant j hd.differentiableAt

theorem graph_domain (n : ℕ) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) (a : ℝ) :
    DomDelta p (d.G n (par a (vOf v z))) := by
  let x := par a (vOf v z)
  let F₀ := d.phase n x.snd (a,d.G n x)
  let D₀ := fderiv ℝ (d.G n) x (par 1 0)
  have he : (fun j => μ p j * d.G n x j) = (fun j => (Q F₀.2 - F₀.1 • D₀ : X) j) := by
    funext j
    have hd := (coeffCL j).hasFDerivAt.comp_hasDerivAt a (d.graph_derivative n hv hz a)
    have hi := d.graph_identity n hv hz a j
    change -μ p j * d.G n x j + Q F₀.2 j =
      deriv (fun t => d.G n (par t (vOf v z)) j) a * F₀.1 at hi
    have hh : deriv (fun t => d.G n (par t (vOf v z)) j) a = D₀ j := hd.deriv
    rw [hh] at hi
    change μ p j * d.G n x j = Q F₀.2 j - F₀.1 * D₀ j
    linarith
  unfold DomDelta
  rw [he]
  exact (Q F₀.2 - F₀.1 • D₀ : X).property

theorem graph_invariant (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z)
    (j : ℕ) (hj : 0 < j) :
    let x := par a (vOf v z);
    -μ p j*d.G n x j + force p n 0 (d.point n x) j =
      deriv (fun t => d.G n (par t (vOf v z)) j) a * d.speed n x := by
  have hx := slowPatch_label a (hv.trans_lt d.vroom) hz
  obtain ⟨hm,hf⟩ := d.phase_modes n ha hv hz.le (d.graph_strict n hx).le (d.graph_mean n hx)
  have hi := d.graph_identity n hv hz a j
  dsimp only [par_snd] at hi
  rw [Q_apply,ite_eq_right hj.ne',hf j hj,hm] at hi
  exact hi

theorem graph_stationary (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z)
    (hc : clip n z = z) (hF : d.speed n (par a (vOf v z)) = 0) :
    Elliptic p n (flat a + d.G n (par a (vOf v z))) (vOf v z) := by
  let x := par a (vOf v z)
  let y := d.G n x
  have hx := slowPatch_label a (hv.trans_lt d.vroom) hz
  refine ⟨?_,⟨?_,?_⟩,d.graph_regular n ha hv hz,fun j => ?_⟩
  · have he : (fun j => μ p j * (flat a+y) j) = fun j => μ p j*y j := by
      ext1 j; cases j <;> simp
    unfold DomDelta
    rw [he]; exact d.graph_domain n hv hz a
  · change P n (flat a+d.G n x) = _
    rw [P_add,P_flat,d.graph_retained _ hx]; rfl
  · change P n (flat v + FoldManifolds.ext z) = _
    rw [P_add,P_flat,← ext_clip,hc]; rfl
  · cases j with
    | zero =>
      rw [μ_zero,zero_mul,force,ite_eq_left (show keeps n 0 by unfold keeps pde; omega)]
      exact hF.symm
    | succ j =>
      have hi := d.graph_invariant n ha hv hz (j+1) (Nat.succ_pos _)
      dsimp only at hi
      rw [hF,mul_zero] at hi
      change μ p (j+1)*(flat a+y) (j+1) = force p n 0 (d.point n x) (j+1)
      change -μ p (j+1)*y (j+1) + force p n 0 (d.point n x) (j+1) = 0 at hi
      simp only [lp.coeFn_add,Pi.add_apply,flat_apply,Nat.succ_ne_zero,ite_false,zero_add]
      linarith

end FrozenPlan

end FoldManifolds
