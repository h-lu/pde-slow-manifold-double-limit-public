module
public import Solution.HeatRows.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating selected rows in either time direction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}

theorem directed_sign (h : 0 ≤ d*(t-τ)) (hr : r ∈ uIcc τ t) :
    0 ≤ d*(t-r) := by
  rcases le_total 0 d with hd|hd
  · rcases hd.eq_or_lt with hd|hd
    · simp [← hd]
    have hu := sub_nonneg.mp (nonneg_of_mul_nonneg_right h hd)
    rw [uIcc_of_le hu] at hr
    exact mul_nonneg hd.le (sub_nonneg.mpr hr.2)
  rcases hd.eq_or_lt with hd|hd
  · simp [hd]
  have hu := sub_nonpos.mp (nonpos_of_mul_nonneg_right h hd)
  rw [uIcc_of_ge hu] at hr
  exact mul_nonneg_of_nonpos_of_nonpos hd.le (sub_nonpos.mpr hr.1)

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem directed_integral (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u)
    (hd : ∀ k, S k → 0 ≤ ν k*(t-τ)) :
    selectRows S (x t) = directed ν S (t-τ) (selectRows S (x τ)) +
      ∫ r in τ..t, directed ν S (t-r) (f r) := by
  have hc : ContinuousOn (fun r => directed ν S (t-r) (f r)) (Icc l u) :=
    (directed_continuous ν S).comp_continuousOn
      (f := fun r => (t-r,f r)) ((continuousOn_const.sub continuousOn_id).prodMk h.load)
  have hi := (hc.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable (μ := volume)
  rw [directed_select]
  apply eq_of_coords
  intro k
  rw [selectRows_apply,lp.coeFn_add,Pi.add_apply,directed_apply]
  change _ = _ + coeffCL k (∫ r in τ..t, directed ν S (t-r) (f r))
  rw [← (coeffCL k).intervalIntegral_comp_comm hi]
  by_cases hk : S k
  · rw [ite_eq_left hk,ite_eq_left hk,directed_factor_eq (hd _ hk),h.between hτ ht k,response]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    change _ = directed ν S (t-r) (f r) k
    rw [directed_apply,ite_eq_left hk,directed_factor_eq (directed_sign (hd _ hk) hr)]
  have hv (r : ℝ) : coeffCL k (directed ν S (t-r) (f r)) = 0 := by
    change directed ν S (t-r) (f r) k = _
    rw [directed_apply,ite_eq_right hk]
  simp [hk,hv]

end Diffusion

end FoldManifolds

