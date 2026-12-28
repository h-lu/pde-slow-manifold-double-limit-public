module
public import Solution.Frozen.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exhaustion of all stationary competitors in the common fluctuation ball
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

theorem forced (n : ℕ) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) :
    HistForce p d.Y d.r (μ p 1/5) (d.phase n (vOf v z)) :=
  (d.history n).force _ (slowPatch_label 0 (hv.trans_lt d.vroom) hz)

theorem phase_reaction (n : ℕ) (ha : |a| ≤ d.A) (v : X) (hw : w 0 = 0) :
    d.phase n v (a,w) = splitModes n (composeX p d.R.f 0 (pt (flat a+w) v)) := by
  have hq : Q w = w := by rw [Q,P_one,hw,flat_zero,sub_zero]
  simp only [phase,frozenForce,Function.comp_apply,frozenInput,d.fix _ ha,hq,par_snd]

theorem phase_modes (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ ≤ d.Z)
    (hw : ‖w‖ ≤ d.Y) (h₀ : w 0 = 0) :
    let X₀ := pt (flat a+w) (vOf v z)
    let F₀ := d.phase n (vOf v z) (a,w)
    F₀.1 = mode p p.R.f 0 X₀ 0 ∧
      ∀ j, 0 < j → F₀.2 j = force p n 0 X₀ j := by
  have h := d.ext.fast_mode (d.physical ha hv hz hw) d.order d.length d.alg
  dsimp only
  rw [d.phase_reaction n ha _ h₀]
  refine ⟨(h 0).symm,fun j hj => ?_⟩
  change P n (Q _) j = _
  rw [P_apply,Q_apply,ite_eq_right hj.ne',force,h]; rfl

theorem graph_exhaust (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z)
    (hw : ‖Q w‖ ≤ d.Y) (h₀ : w 0 = a) (he : Elliptic p n w (vOf v z)) :
    w = flat a + d.G n (par a (vOf v z)) := by
  have hz₀ : Q w 0 = 0 := by simp [Q_apply]
  have hd : flat a + Q w = w := by rw [Q,P_one,h₀,add_sub_cancel]
  obtain ⟨hm,hf⟩ := d.phase_modes n ha hv hz.le hw hz₀
  rw [hd] at hm hf
  have hh : Q w = d.G n (par a (vOf v z)) := by
    rw [d.graph_formula]
    refine (d.forced n hv hz).exhaust d.length hw hz₀ ?_ (fun j hj => ?_)
    · have he₀ := he.2.2.2 0
      rw [μ_zero,zero_mul,force,ite_eq_left (show keeps n 0 by unfold keeps pde; omega)] at he₀
      exact hm.trans he₀.symm
    · rw [Q_apply,ite_eq_right hj.ne',hf j hj]
      exact he.2.2.2 j
  rw [← hh,hd]

end FrozenPlan

end FoldManifolds
