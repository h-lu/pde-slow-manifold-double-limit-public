module
public import Solution.HighColumns.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifting the spectral origin in a forced heat equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}

theorem Diffusion.shifted (h : Diffusion ν τ L f₀ g₀) (a t : ℝ) :
    Diffusion (fun j => ν j-a) τ L (fun r => Real.exp (a*(r-t)) • f₀ r)
      (fun r => Real.exp (a*(r-t)) • g₀ r) := by
  have hc : Continuous (fun r => Real.exp (a*(r-t))) :=
    (continuous_const.mul (continuous_id'.sub continuous_const)).rexp
  refine ⟨h.order,hc.continuousOn.smul h.cont,hc.continuousOn.smul h.load,?_⟩
  intro r hr j
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have hd := (((hasDerivAt_id' r).sub_const t).const_mul a).exp
  convert hd.mul (h.ode r hr j) using 1
  ring

theorem tail_contraction (m : ℕ) (x : X) : ‖x-P m x‖ ≤ ‖x‖ := by
  apply norm_le_of_coords
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,P_apply]
  split <;> simp

theorem Diffusion.bound_above (h : Diffusion ν τ t f₀ g₀) (hd : 0 < D₀)
    (hν : ∀ j ≥ m, D₀ ≤ ν j-a) (h₀ : P m (f₀ τ) = f₀ τ)
    (hb : ∀ r ∈ Icc τ t, Real.exp (a*(r-t))*‖g₀ r‖ ≤ D₁) :
    ‖f₀ t-P m (f₀ t)‖ ≤ D₁/D₀ := by
  have hq := ((h.gapped m).shifted a t)
  have hD := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans
    (hb _ (right_mem_Icc.mpr h.order))
  have hs := hq.uniform_bound hd (fun j => by
    split
    · exact hν _ le_rfl
    next hj => exact hν j (le_of_not_gt (fun h => hj (.inr h)))) hD (fun r hr => by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (tail_contraction _ _) (Real.exp_pos _).le).trans (hb r hr))
    (right_mem_Icc.mpr h.order)
  simpa only [h₀,sub_self,smul_zero,norm_zero,zero_add,mul_zero,Real.exp_zero,one_smul] using hs

end FoldManifolds

