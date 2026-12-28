module
public import Solution.Observed.Original
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward integration on a frequency block below the weight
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

theorem Diffusion.bound_low (h : Diffusion ν 0 U x₀ f₀) (hD : 0 < D₀)
    (hd : ∀ j, keeps m j → D₀ ≤ a-ν j) (hx : ∀ j, keeps m j → x₀ U j = 0)
    (hf : ∀ r ∈ Icc 0 U, Real.exp (a*r)*‖f₀ r‖ ≤ K) :
    ‖P m (x₀ 0)‖ ≤ K/D₀ := by
  let d := fun j => max D₀ (a-ν j)
  let g := fun r => fieldHeat d r (Real.exp (a*r) • f₀ r)
  have hh (j) : D₀ ≤ d j := le_max_left _ _
  have hc : ContinuousOn g (Icc 0 U) :=
    (fieldHeat_continuous d).comp_continuousOn
      (f := fun r => (r,Real.exp (a*r) • f₀ r))
      (continuousOn_id.prodMk ((continuous_const.mul continuous_id').rexp.continuousOn.smul h.load))
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) h.order
  have he : P m (x₀ 0) = P m (∫ r in U..0, g r) := by
    apply eq_of_coords
    intro j
    rw [P_apply,P_apply]
    split
    next hj =>
      have he : Heat (ν j) 0 U (fun r => x₀ r j) (fun r => f₀ r j) :=
        heat_of_ode ((coeffCL j).continuous.comp_continuousOn h.cont)
          ((coeffCL j).continuous.comp_continuousOn h.load) (fun r hr => h.ode r hr j)
      change x₀ 0 j = coeffCL j (∫ r in U..0, g r)
      rw [← (coeffCL j).intervalIntegral_comp_comm hi.symm]
      have hb := he.backward (right_mem_Icc.mpr h.order)
      dsimp only at hb
      rw [hb,hx _ hj,mul_zero,zero_sub,intervalIntegral.integral_symm,neg_neg]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge h.order]
      intro r hr
      dsimp only
      rw [coeffCL_apply,show g r = fieldHeat d r (Real.exp (a*r) • f₀ r) from rfl,
        fieldHeat_apply (fun j => hD.le.trans (hh j)) hr.1,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
        ← mul_assoc,← Real.exp_add,show d j = a-ν j from max_eq_right (hd _ hj)]
      congr 2
      ring
    rfl
  rw [he]
  have hK : 0 ≤ K := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans
    (hf 0 (left_mem_Icc.mpr h.order))
  refine (norm_P_le _ _).trans (norm_integral_decaying hD hK ?_)
  rw [uIcc_of_ge h.order]
  intro r hr
  rw [zero_sub,abs_neg,abs_of_nonneg hr.1]
  refine (fieldHeat_decay hD.le hh hr.1 _).trans (mul_le_mul_of_nonneg_left ?_
    (Real.exp_pos _).le)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hf _ hr

end FoldManifolds
