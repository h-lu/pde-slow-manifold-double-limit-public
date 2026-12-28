module
public import Solution.Outgoing.Orbit
public import Solution.Reduced.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The retained slow feedback as a function of fast mean, slow fluctuation and slow mean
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
variable {y : SpeedArg}

def unprojectedSlow (n : ℕ) := composeX p d.R.g 0 ∘ d.state n
def feedback (n : ℕ) (y : SpeedArg) := P n (Q (d.unprojectedSlow n y))

theorem unprojectedSlow_jets :
    ∃ M, ∀ n, JetBounds (speedDomain d.A d.V d.Z) 3 M (d.unprojectedSlow n) := by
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
  obtain ⟨M,hM⟩ := composeX_global_bounds d.order d.length d.alg d.ext.slow
    (show 0 < K*N+1 by positivity) 0 3
  exact ⟨_,fun n => hM.comp (hN n) (ht n)⟩

theorem feedback_zero (n : ℕ) (y : SpeedArg) : d.feedback n y 0 = 0 := by
  simp [feedback,P_apply,Q_apply]

theorem feedback_cont (n : ℕ) :
    ContinuousOn (d.feedback n) (speedDomain d.A d.V d.Z) := by
  obtain ⟨_,h⟩ := d.unprojectedSlow_jets
  exact (projectionCL n).continuous.comp_continuousOn (removeCL.continuous.comp_continuousOn
    (h n).cont)

theorem feedback_linear :
    ∃ M ≥ 0, ∀ n, ∀ y ∈ speedDomain d.A d.V d.Z, ‖d.feedback n y‖ ≤ M*‖y.1.snd‖ := by
  obtain ⟨M,h⟩ := d.unprojectedSlow_jets
  refine ⟨M,(h 0).nn,fun n y hy => ?_⟩
  let q := (par y.1.fst 0,y.2)
  have hq : q ∈ speedDomain d.A d.V d.Z := ⟨hy.1,by simpa [q] using d.zpos,hy.2.2⟩
  have hi := (h n).diff (speedDomain_convex _ _ _) hq hy
  have he : Q (d.unprojectedSlow n q) = 0 := by
    rw [unprojectedSlow,Function.comp_apply,d.state_flat _ _ hy.2.2,composeX_flat d.order d.length]
    simp [Q]
  have hn : ‖y-q‖ = ‖y.1.snd‖ := by
    have hy' : y.1 - par y.1.fst 0 = par 0 y.1.snd := by
      change par y.1.fst y.1.snd - _ = _
      rw [par_sub,sub_self,sub_zero]
    simp [q,Prod.norm_def,hy']
  rw [hn] at hi
  refine (norm_P_le _ _).trans ?_
  have hf := (norm_Q_le _).trans hi
  rw [Q_sub,he,sub_zero] at hf
  exact hf

theorem slow_modes (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) (j : ℕ) :
    (flat (-1) + d.feedback n (par a z,v)) j =
      FoldManifolds.slow p n 0 (d.point n (par a (vOf v z))) j := by
  have hx := slowPatch_label a (hv.trans_lt d.vroom) hz
  have hp := d.physical ha hv hz.le (d.graph_strict n hx).le
  have he := (d.ext.modes hp).2
  rw [lp.coeFn_add,Pi.add_apply,flat_apply,feedback,P_apply,Q_apply,unprojectedSlow,
    Function.comp_apply,state,Function.comp_apply,assemblePoint_apply,par_fst,par_snd,
    composeX,pack_apply (composeX_global d.order d.length d.alg d.ext.slow 0 _).1,FoldManifolds.slow]
  dsimp only [point,par_fst,par_snd]
  rw [he]
  by_cases h : j = 0 <;> simp [h]

end FrozenPlan


end FoldManifolds

