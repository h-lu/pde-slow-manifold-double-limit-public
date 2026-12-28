module
public import Solution.Diffusion.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential weights and the mean-zero spectral gap
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {e d l u t a b K B c α β r : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g : ℝ → X} {Y Z F G : Path}

def fieldWeight (a l t : ℝ) := Real.exp (-a*(t-l))
def fieldNorm (a l : ℝ) (x : ℝ → X) (t : ℝ) := fieldWeight a l t * ‖x t‖
def weightedField (a l : ℝ) (x : ℝ → X) (t : ℝ) := fieldWeight a l t • x t

theorem fieldWeight_pos (a l t : ℝ) : 0 < fieldWeight a l t := Real.exp_pos _
theorem fieldWeight_cont (a l : ℝ) : Continuous (fieldWeight a l) := by unfold fieldWeight; fun_prop
@[simp] theorem fieldWeight_start (a l : ℝ) : fieldWeight a l l = 1 := by simp [fieldWeight]
theorem weightedField_norm (a l : ℝ) (x : ℝ → X) (t : ℝ) :
    ‖weightedField a l x t‖ = fieldNorm a l x t := by
  rw [weightedField,norm_smul,Real.norm_of_nonneg (fieldWeight_pos _ _ _).le]; rfl

theorem fieldNorm_le : fieldNorm a l x t ≤ B ↔ ‖x t‖ ≤ B*Real.exp (a*(t-l)) := by
  rw [fieldNorm,fieldWeight,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm]

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem weight (a : ℝ) : Diffusion (fun j => ν j+a) l u
    (weightedField a l x) (weightedField a l f) := by
  refine ⟨h.order,(fieldWeight_cont a l).continuousOn.smul h.cont,
    (fieldWeight_cont a l).continuousOn.smul h.load,?_⟩
  intro t ht j
  have he : HasDerivAt (fieldWeight a l) (-a*fieldWeight a l t) t := by
    unfold fieldWeight
    simpa only [mul_one,mul_comm] using!
      ((((hasDerivAt_id' t).sub_const l).const_mul (-a)).exp)
  simp only [weightedField,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert he.mul (h.ode t ht j) using 1
  ring

theorem shift_rate (b : ℝ) :
    Diffusion (fun j => ν j+b) l u x (fun t => f t + b • x t) := by
  refine ⟨h.order,h.cont,h.load.add ((continuousOn_const (c := b)).smul h.cont),?_⟩
  intro t ht j
  simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert h.ode t ht j using 1
  ring

theorem fluctuation :
    Diffusion (fun j => if j = 0 then ν 1 else ν j) l u (Q ∘ x) (Q ∘ f) := by
  refine ⟨h.order,removeCL.continuous.comp_continuousOn h.cont,
    removeCL.continuous.comp_continuousOn h.load,?_⟩
  intro t ht j
  by_cases hj : j = 0
  · simp only [Function.comp_apply,hj,Q_apply,ite_true,mul_zero,add_zero]
    exact hasDerivAt_const _ _
  · simp only [Function.comp_apply,Q_apply,ite_eq_right hj]
    exact h.ode t ht j

theorem change_rate (hh : ∀ t ∈ Ioo l u, ∀ j, ν j = ν' j ∨ x t j = 0) :
    Diffusion ν' l u x f := by
  refine ⟨h.order,h.cont,h.load,fun t ht j => ?_⟩
  have ha := h.ode t ht j
  rcases hh t ht j with he|he
  · rwa [← he]
  · simp only [he,mul_zero,zero_add] at ha ⊢
    exact ha

theorem weighted_bound (hd : 0 < d) (hν : ∀ j, d ≤ ν j+a)
    (hB : 0 ≤ B) (hf : ∀ r ∈ Icc l u, fieldNorm a l f r ≤ B) (ht : t ∈ Icc l u) :
    fieldNorm a l x t ≤ ‖x l‖ + B/d := by
  have hi := (h.weight a).estimate hd hν hB (fun r hr => by
    rw [weightedField_norm]; exact hf r hr) ht
  rw [weightedField_norm,weightedField,fieldWeight_start,one_smul] at hi
  exact hi.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd.le) (sub_nonneg.mpr ht.1)))) le_rfl)

theorem maximum (a : ℝ) : ∃ B ≥ 0, (∀ t ∈ Icc l u, fieldNorm a l x t ≤ B) ∧
    ∀ d > 0, (∀ j, d ≤ ν j+a) → ∀ K ≥ 0, (∀ t ∈ Icc l u, fieldNorm a l f t ≤ K) →
      B ≤ ‖x l‖ + K/d := by
  have hc : ContinuousOn (fieldNorm a l x) (Icc l u) :=
    (fieldWeight_cont a l).continuousOn.mul h.cont.norm
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.order) hc
  exact ⟨_,mul_nonneg (fieldWeight_pos a l t).le (norm_nonneg _),fun _ hr => hm hr,
    fun _ hd hν _ hK hf => h.weighted_bound hd hν hK hf ht⟩

end Diffusion


end FoldManifolds
