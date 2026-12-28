module
public import Solution.SlowTail.Discard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A short initial heat interval on finitely supported data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}

theorem Diffusion.short_change (h : Diffusion ν a₀ t x₀ f₀)
    (hν : ∀ j, 0 ≤ ν j) (hK : 0 ≤ K) (hm : P m (x₀ a₀) = x₀ a₀)
    (hk : ∀ j, keeps m j → ν j ≤ K) (hf : ∀ r ∈ Icc a₀ t, ‖f₀ r‖ ≤ C) :
    ‖x₀ t - x₀ a₀‖ ≤ (t-a₀)*(K*‖x₀ a₀‖+C) := by
  have ht := sub_nonneg.mpr h.order
  rw [h.integral hν (right_mem_Icc.mpr h.order),add_sub_right_comm,mul_add,← mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_le_of_coords_mul (by positivity) (fun j => ?_)
    rw [lp.coeFn_sub,Pi.sub_apply,fieldHeat_apply hν ht,← sub_one_mul,abs_mul]
    by_cases hj : keeps m j
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [neg_mul,mul_comm _ K]
      have ha := exp_gap (mul_nonneg (hν j) ht) (right_mem_Ioc.mpr zero_lt_one)
      rw [Real.rpow_one] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right (hk _ hj) ht)
    simp [P_eq_iff.mp hm _ hj]
  · rw [mul_comm (t-a₀) C,← abs_of_nonneg ht]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le h.order]
    intro v hv
    have hi := fieldHeat_decay le_rfl hν (sub_nonneg.mpr hv.2) (f₀ v)
    rw [neg_zero,zero_mul,Real.exp_zero,one_mul] at hi
    exact hi.trans (hf _ (Ioc_subset_Icc_self hv))

def firstLoss (p : Data) (l : ℕ) (b C : ℝ) :=
  μ p 1 + forceLip p l b C * (Real.exp (forceLip p l b C) * (rootLip p+1))

theorem firstLoss_bound (hh : 1/2 < p.h) (ha : 0 ≤ a)
    (hE : (μ p 1 + a) * (J p e:ℝ)⁻¹ ≤ 1/4) :
    (0-past p e)*(μ p (J p e)+a) ≤ 1/4 := by
  have ht : 0 ≤ 0-past p e := sub_nonneg.mpr (past_bounds p hh e).2.le
  have hj : 1 ≤ (J p e:ℝ) := Nat.one_le_cast.mpr (J_pos _ _)
  have hh₁ : (0-past p e)*(J p e:ℝ)^2 ≤ (J p e:ℝ)⁻¹ := by
    rw [zero_sub]
    exact past_estimate hh _
  have hh₂ : 0-past p e ≤ (J p e:ℝ)⁻¹ :=
    (le_mul_of_one_le_right ht (one_le_pow₀ hj)).trans hh₁
  rw [μ_eq_mul_sq p (J p e)]
  linarith only [hE,mul_le_mul_of_nonneg_left hh₁ (μ_nonneg p 1),
    mul_le_mul_of_nonneg_right hh₂ ha]

end FoldManifolds

