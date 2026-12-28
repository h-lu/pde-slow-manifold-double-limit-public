module
public import Solution.PacketPair.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact response of two high modes, integrated up to the finite right edge
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}

def pairDecay (p : Data) (e : ℝ) (j k m : ℕ) :=
  slowRate p e k + slowRate p e m - slowRate p e j

def pulseIntegral (p : Data) (e : ℝ) (j k m : ℕ) :=
  ∫ s in (0:ℝ)..last p e, Real.exp (-(pairDecay p e j k m)*s)

theorem heat_axis (p : Data) (he : 0 ≤ e) (ht : 0 ≤ t) (j : ℕ) :
    freeHeat (slowRate p e) 0 (axis j) t = Real.exp (-slowRate p e j*t) • axis j := by
  apply eq_of_coords
  intro k
  rw [freeHeat,sub_zero,fieldHeat_apply (slowRate_nonneg p he) ht]
  by_cases hk : k = j <;> simp [hk]

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem form_axes (hj : 0 < j) (k m : ℕ) :
    pulseForm p e a j (axis k) (axis m) =
      a * pairWeight p k m j * pulseIntegral p e j k m := by
  rw [pulseForm,delivered,pulseIntegral,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.last_nn]
  intro t ht
  simp only [sub_zero,heat_axis p h.he.1.le ht.1,slowProduct,P_pde,lp.coeFn_smul,Pi.smul_apply,
    Q_apply,ite_eq_right hj.ne',smul_eq_mul,mulX_smul_left h.hh h.hL,mulX_smul_right h.hh h.hL,
    axes_product h.hh h.hL]
  have he : Real.exp (-(pairDecay p e j k m)*t) =
      Real.exp (slowRate p e j*t) * Real.exp (-slowRate p e k*t) * Real.exp (-slowRate p e m*t) := by
    rw [← Real.exp_add,← Real.exp_add]
    unfold pairDecay
    congr 1
    ring
  rw [he]
  ring

theorem form_far (hs : j < k+m) (hd : beat k m ≠ j) :
    pulseForm p e a j (axis k) (axis m) = 0 := by
  rcases j.eq_zero_or_pos with rfl|hj
  · exact pulseForm_zero _ _
  rw [h.form_axes hj,pairWeight_zero h.hL hs.ne' hd,mul_zero,zero_mul]

theorem form_self (hj : j < k) : pulseForm p e a j (axis k) (axis k) = 0 := by
  rcases j.eq_zero_or_pos with rfl|hj'
  · exact pulseForm_zero _ _
  exact h.form_far (by omega) (by unfold beat; omega)

end SlowBox

end FoldManifolds

