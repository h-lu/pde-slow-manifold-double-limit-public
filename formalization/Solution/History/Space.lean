module
public import Solution.History.Calculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A complete space for each weight and sharp absorption of linear estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


abbrev HistSpace := BoundedContinuousFunction ℝ Phase

def grow (α : ℝ) (x : HistSpace) : History := fun t => historyWeight α t • x t

variable {α β M N q₀ : ℝ} {u v : History} {x y : HistSpace}

@[simp] theorem grow_zero (α : ℝ) : grow α 0 = 0 := by funext t; simp [grow]

theorem grow_sub (α : ℝ) (x y : HistSpace) : grow α (x-y) = grow α x - grow α y := by
  funext t; simp [grow,smul_sub]

theorem grow_continuous (α t : ℝ) : Continuous (fun x : HistSpace => grow α x t) :=
  (continuous_const (y := historyWeight α t)).smul
    ((BoundedContinuousFunction.evalCLM ℝ t : HistSpace →L[ℝ] Phase).continuous)

theorem grow_bound (α : ℝ) (x : HistSpace) : HistBound α ‖x‖ (grow α x) := by
  refine ⟨(historyWeight_continuous α).smul x.continuous,norm_nonneg _,fun t => ?_⟩
  rw [grow,norm_smul,Real.norm_eq_abs,abs_of_pos (historyWeight_pos _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (x.norm_coe_le_norm _) (historyWeight_pos _ _).le

theorem grow_iff : HistBound α M (grow α x) ↔ ‖x‖ ≤ M := by
  refine ⟨fun h => (BoundedContinuousFunction.norm_le h.nonneg).mpr (fun t => ?_),
    fun h => (grow_bound α x).mono le_rfl h⟩
  have ht := h.bound t
  rw [grow,norm_smul,Real.norm_eq_abs,abs_of_pos (historyWeight_pos _ _),mul_comm] at ht
  exact (mul_le_mul_iff_left₀ (historyWeight_pos _ _)).mp ht

theorem grow_dist (α : ℝ) (x y : HistSpace) : HistBound α (dist x y) (grow α x - grow α y) := by
  rw [← grow_sub,dist_eq_norm]
  exact grow_bound _ _

theorem HistBound.realize (h : HistBound α M u) : ∃ x : HistSpace, grow α x = u := by
  let f : C(ℝ,Phase) := ⟨fun t => (historyWeight α t)⁻¹ • u t,
    ((historyWeight_continuous α).inv₀ (fun t => (historyWeight_pos α t).ne')).smul h.cont⟩
  have hf (t : ℝ) : ‖f t‖ ≤ M := by
    change ‖(historyWeight α t)⁻¹ • u t‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (historyWeight_pos _ _)),
      inv_mul_le_iff₀ (historyWeight_pos _ _),mul_comm]
    exact h.bound _
  let x := BoundedContinuousFunction.mkOfBound f (M+M) (fun t s => by
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (add_le_add (hf _) (hf _)))
  exact ⟨x,funext fun t => smul_inv_smul₀ (historyWeight_pos α t).ne' (u t)⟩

theorem HistBound.absorb (h : HistBound α M u) (hq : q₀ < 1)
    (h₁ : ∀ C, HistBound α C u → HistBound α (N + q₀*C) u) :
    HistBound α (N / (1-q₀)) u := by
  obtain ⟨x,hx⟩ := h.realize
  subst u
  have hh := grow_iff.mp (h₁ _ (grow_bound α x))
  exact grow_iff.mpr ((le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith))


end FoldManifolds
