module
public import Solution.Frozen.SpeedDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean velocity as a uniformly smooth scalar function on the full graph box
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ}
namespace FrozenPlan

variable (d : FrozenPlan p K) {n : ℕ} {x : D} {a v : ℝ} {z : W} {w : X}

variable {y : SpeedArg}

def velocity (n : ℕ) := coeffCL 0 ∘ (composeX p d.R.f 0 ∘ d.state n)

theorem velocity_jets :
    ∃ M ≥ 0, ∀ n, JetBounds (speedDomain d.A d.V d.Z) 3 M (d.velocity n) := by
  obtain ⟨N,hN⟩ := d.state_jets
  have hn := (hN 0).nn
  have hk := d.kpos
  have ht (n) : MapsTo (d.state n) (speedDomain d.A d.V d.Z) (fieldRegion K (K*N+1) 0) := by
    intro y hy
    have hb := (hN n).norm_le hy
    exact ⟨(mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le _ (d.state n y)).trans hb)
      hk.le).trans_lt (lt_add_one _),
      (mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ (d.state n y)).trans hb)
        hk.le).trans_lt (lt_add_one _),by rw [abs_zero]; positivity⟩
  obtain ⟨M,hM⟩ := composeX_global_bounds d.order d.length d.alg d.ext.fast
    (show 0 < K*N+1 by positivity) 0 3
  have h (n) := (hM.comp (hN n) (ht n)).map (coeffCL 0)
  exact ⟨_,(h 0).nn,h⟩

theorem velocity_eq (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) :
    d.velocity n (par a z,v) = d.speed n (par a (vOf v z)) := by
  have hx := slowPatch_label a (hv.trans_lt d.vroom) hz
  have hp := d.physical ha hv hz.le (d.graph_strict n hx).le
  rw [velocity,Function.comp_apply,Function.comp_apply,state,Function.comp_apply,
    assemblePoint_apply,par_fst,par_snd]
  exact (d.ext.fast_mode hp d.order d.length d.alg 0).symm

theorem state_flat (n : ℕ) (a : ℝ) (hv : |v| ≤ d.V) :
    d.state n (par a 0,v) = pt (flat a) (flat v) := by
  simp only [state,point,Function.comp_apply,assemblePoint_apply,par_fst,par_snd,vOf,ext_zero,
    add_zero,d.graph_flat n a (hv.trans_lt d.vroom)]

theorem velocity_flat (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) :
    d.velocity n (par a 0,v) = p.R.f (a,v,0) := by
  rw [velocity,Function.comp_apply,Function.comp_apply,d.state_flat _ _ hv,
    composeX_flat d.order d.length,coeffCL_apply,flat_apply,ite_eq_left rfl]
  exact (d.ext.values _ (ha.trans d.aroom.le) _ (hv.trans d.vroom.le)).1

theorem state_diff (n : ℕ) (hy : y ∈ speedDomain d.A d.V d.Z) :
    HasFDerivAt (d.state n) (fderiv ℝ (d.state n) y) y := by
  obtain ⟨_,hm⟩ := d.state_jets
  exact (hm n).hasFDerivAt hy

theorem state_average (n : ℕ) (hy : y ∈ speedDomain d.A d.V d.Z) (w : SpeedArg) :
    let h := fderiv ℝ (d.state n) y w
    h.fst 0 = w.1.fst ∧ h.snd 0 = w.2 := by
  have hd := d.state_diff n hy
  have h₁ : aMeanCL ∘ d.state n =ᶠ[𝓝 y] ⇑readMean := by
    have hu := (slowPatch_open _ _).mem_nhds (d.assemble_mem hy)
    filter_upwards [assemblePoint.continuous.continuousAt hu] with q hq
    change (flat (assemblePoint q).fst + d.G n (assemblePoint q)) 0 = readMean q
    rw [lp.coeFn_add,Pi.add_apply,d.graph_mean n hq]; simp
  have h₂ : bMeanCL ∘ d.state n = ⇑(ContinuousLinearMap.snd ℝ D ℝ) := by
    funext q
    change (assemblePoint q).snd 0 = q.2
    rw [assemblePoint_apply,par_snd,vOf_zero_apply]
  have hf := (aMeanCL.hasFDerivAt.comp y hd).unique
    (readMean.hasFDerivAt.congr_of_eventuallyEq h₁)
  have hg := (bMeanCL.hasFDerivAt.comp y hd).unique
    ((ContinuousLinearMap.snd ℝ D ℝ).hasFDerivAt.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq h₂))
  exact ⟨congrArg (fun T : SpeedArg →L[ℝ] ℝ => T w) hf,
    congrArg (fun T : SpeedArg →L[ℝ] ℝ => T w) hg⟩

theorem velocity_diff_flat (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (w : SpeedArg) :
    fderiv ℝ (d.velocity n) (par a 0,v) w =
      fu p.R (a,v,0)*w.1.fst + fv p.R (a,v,0)*w.2 := by
  let y := (par a 0,v)
  have hy : y ∈ speedDomain d.A d.V d.Z := ⟨ha,by simpa [y] using d.zpos,hv⟩
  have hf := (composeX_global d.order d.length d.alg d.ext.fast 0 (d.state n y)).2
  have hd := (coeffCL 0).hasFDerivAt.comp y (hf.comp y (d.state_diff n hy))
  obtain ⟨h₁,h₂⟩ := d.state_average n hy w
  obtain ⟨hf₁,hf₂⟩ := d.tests.partials d.ext (ha.trans_lt d.aroom) (hv.trans_lt d.vroom)
    d.hA.le d.hV.le
  rw [velocity,hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  unfold y
  rw [d.state_flat n a hv,compositionD_flat d.order d.length,hf₁,hf₂]
  change fu p.R (a,v,0)*(fderiv ℝ (d.state n) y w).fst 0 +
    fv p.R (a,v,0)*(fderiv ℝ (d.state n) y w).snd 0 = _
  rw [h₁,h₂]

end FrozenPlan

end FoldManifolds
