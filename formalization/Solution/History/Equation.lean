module
public import Solution.History.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The invariant graph equation via the left derivative at time zero
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {α M a Y L σ : ℝ} {f : ℝ → X} {F : Phase → Phase} {u : History}

theorem pastHigh_left (ha : α < μ p 1) (hf : HistBound α M f) (j : ℕ) :
    HasDerivWithinAt (fun t => pastHigh p f t j)
      (-μ p j*pastHigh p f 0 j + Q (f 0) j) (Iic 0) 0 := by
  let g := fun s => Real.exp (μ p j*s) * Q (f s) j
  have hc : Continuous g := (continuous_const.mul continuous_id').rexp.mul
    ((coeffCL j).continuous.comp (removeCL.continuous.comp hf.cont))
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := (exp_rate_deriv (-μ p j) 0).fun_mul (hi.const_add (pastHigh p f 0 j))
  have h₀ : g 0 = Q (f 0) j := by simp [g]
  simp only [mul_zero,Real.exp_zero,one_mul,h₀,intervalIntegral.integral_same,add_zero] at hd
  apply hd.hasDerivWithinAt.congr _ (by simp)
  intro s hs
  have hh := pastHigh_transfer ha hf le_rfl (show s ≤ 0 from hs) j
  rw [mul_zero,Real.exp_zero,one_mul] at hh
  rw [neg_mul,Real.exp_neg,← hh,inv_mul_cancel_left₀ (Real.exp_pos _).ne']

theorem PastSolution.velocity (h : PastSolution p Y σ a F u) (hf : HistForce p Y L σ F) :
    HasDerivWithinAt (fun t => (u t).1) (F (u 0)).1 (Iic 0) 0 := by
  have hc := (hf.forcing h.growth.cont h.stays).fst.cont
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply (hi.const_add a).hasDerivWithinAt.congr _ (by simp [h.mean_zero])
  intro s hs
  rw [h.mean s,min_eq_left (show s ≤ 0 from hs)]
  rfl

theorem PastSolution.row (h : PastSolution p Y σ a F u) (hf : HistForce p Y L σ F) (j : ℕ) :
    HasDerivWithinAt (fun t => (u t).2 j) (-μ p j*(u 0).2 j + Q (F (u 0)).2 j) (Iic 0) 0 := by
  have hi := pastHigh_left (hf.gap.pos.trans hf.gap.alpha_lt) (hf.forcing h.growth.cont h.stays).snd j
  rw [h.high 0]
  exact hi.congr (fun s _ => congrArg (fun x : X => x j) (h.high s))
    (congrArg (fun x : X => x j) (h.high 0))

theorem HistForce.invariant (hf : HistForce p Y L σ F)
    (j : ℕ) (hd : DifferentiableAt ℝ (fun t => pastGraph p Y σ F t j) a) :
    let y := pastGraph p Y σ F a;
    -μ p j*y j + Q (F (a,y)).2 j =
      deriv (fun t => pastGraph p Y σ F t j) a * (F (a,y)).1 := by
  let u := pastOrbit p Y σ a F
  let g := fun t => pastGraph p Y σ F t j
  have h : PastSolution p Y σ a F u := hf.orbit a
  have he : u 0 = (a,pastGraph p Y σ F a) := Prod.ext h.mean_zero rfl
  have hg : HasDerivAt g (deriv g a) (u 0).1 := by rw [h.mean_zero]; exact hd.hasDerivAt
  have ht := hg.comp_hasDerivWithinAt 0 (h.velocity hf)
  have hre : ∀ s ∈ Iic (0:ℝ), (u s).2 j = g (u s).1 :=
    fun s hs => congrArg (fun x : X => x j) (h.on_graph hf hs)
  have heq := (uniqueDiffWithinAt_Iic 0).eq_deriv _ (h.row hf j)
    (ht.congr hre (hre _ le_rfl))
  rw [he] at heq
  exact heq


end FoldManifolds
