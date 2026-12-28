module
public import Solution.LinearFlow.Integral
public import Solution.Mixed.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-field estimates for the full diagonal heat evolution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {e d l u t a b K B c α β r : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g : ℝ → X} {Y Z F G : Path}

structure Diffusion (ν : ℕ → ℝ) (l u : ℝ) (x f : ℝ → X) : Prop where
  order : l ≤ u
  cont : ContinuousOn x (Icc l u)
  load : ContinuousOn f (Icc l u)
  ode : ∀ t ∈ Ioo l u, ∀ j, HasDerivAt (fun r => x r j) (-ν j*x t j + f t j) t

def fieldHeat (ν : ℕ → ℝ) (t : ℝ) (x : X) := diagonal (damping ν t) x

theorem fieldHeat_continuous (ν : ℕ → ℝ) :
    Continuous (fun z : ℝ × X => fieldHeat ν z.1 z.2) :=
  continuous_diagonal (damping_le ν) (fun j => by unfold damping; fun_prop)

theorem fieldHeat_apply (hν : ∀ j, 0 ≤ ν j) (ht : 0 ≤ t) (x : X) (j : ℕ) :
    fieldHeat ν t x j = Real.exp (-ν j*t) * x j := by
  rw [fieldHeat,diagonal_apply (damping_le _ _),damping,max_eq_right (hν _),max_eq_right ht]

theorem fieldHeat_decay (hd : 0 ≤ d) (hν : ∀ j, d ≤ ν j) (ht : 0 ≤ t) (x : X) :
    ‖fieldHeat ν t x‖ ≤ Real.exp (-d*t)*‖x‖ := by
  apply norm_le_of_coords_mul (Real.exp_pos _).le
  intro j
  rw [fieldHeat_apply (fun j => hd.trans (hν j)) ht,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hν _)) ht)) (abs_nonneg _)

theorem Evolution.fast_heat (h : Evolution p n e l u Y F) :
    Diffusion (μ p) l u (fun t => (Y t).fst) (fun t => (F t).fst) :=
  ⟨h.1,fastCL.continuous.comp_continuousOn h.2.1,fastCL.continuous.comp_continuousOn h.2.2.1,
    fun _ ht j => (h.ode ht j).1⟩

theorem Evolution.slow_heat (h : Evolution p n e l u Y F) :
    Diffusion (fun j => e*μ p j) l u (fun t => (Y t).snd) (fun t => (F t).snd) :=
  ⟨h.1,slowCL.continuous.comp_continuousOn h.2.1,slowCL.continuous.comp_continuousOn h.2.2.1,
    fun _ ht j => (h.ode ht j).2⟩

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem restrict (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) : Diffusion ν a b x f :=
  ⟨hab,h.cont.mono (Icc_subset_Icc ha hb),h.load.mono (Icc_subset_Icc ha hb),
    fun _ ht => h.ode _ (Ioo_subset_Ioo ha hb ht)⟩

theorem sub (h' : Diffusion ν l u y g) : Diffusion ν l u (x-y) (f-g) := by
  refine ⟨h.order,h.cont.sub h'.cont,h.load.sub h'.load,fun t ht j => ?_⟩
  simp only [Pi.sub_apply,lp.coeFn_sub]
  rw [mul_sub,sub_add_sub_comm]
  exact (h.ode t ht j).sub (h'.ode t ht j)

theorem integral (hν : ∀ j, 0 ≤ ν j) (ht : t ∈ Icc l u) :
    x t = fieldHeat ν (t-l) (x l) + ∫ r in l..t, fieldHeat ν (t-r) (f r) := by
  have hc : ContinuousOn (fun r => fieldHeat ν (t-r) (f r)) (Icc l u) :=
    (fieldHeat_continuous ν).comp_continuousOn
      (f := fun r => (t-r,f r)) ((continuousOn_const.sub continuousOn_id).prodMk h.load)
  have hi := (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  apply eq_of_coords
  intro j
  have he : Heat (ν j) l u (fun r => x r j) (fun r => f r j) :=
    heat_of_ode ((coeffCL j).continuous.comp_continuousOn h.cont)
      ((coeffCL j).continuous.comp_continuousOn h.load) (fun r hr => h.ode r hr j)
  refine (he _ ht).trans ?_
  rw [lp.coeFn_add,Pi.add_apply,fieldHeat_apply hν (sub_nonneg.mpr ht.1)]
  congr 1
  change _ = coeffCL j (∫ r in l..t, fieldHeat ν (t-r) (f r))
  rw [← (coeffCL j).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun r hr => (fieldHeat_apply hν (sub_nonneg.mpr hr.2) _ j).symm

theorem estimate (hd : 0 < d) (hν : ∀ j, d ≤ ν j)
    (hB : 0 ≤ B) (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ B) (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ Real.exp (-d*(t-l))*‖x l‖ + B/d := by
  rw [h.integral (fun j => hd.le.trans (hν j)) ht]
  refine (norm_add_le _ _).trans (add_le_add (fieldHeat_decay hd.le hν (sub_nonneg.mpr ht.1) _)
    (norm_integral_decaying hd hB ?_))
  rw [uIcc_of_le ht.1]
  intro r hr
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact (fieldHeat_decay hd.le hν (sub_nonneg.mpr hr.2) _).trans
    (mul_le_mul_of_nonneg_left (hf r (Icc_subset_Icc_right ht.2 hr)) (Real.exp_pos _).le)

end Diffusion


end FoldManifolds
