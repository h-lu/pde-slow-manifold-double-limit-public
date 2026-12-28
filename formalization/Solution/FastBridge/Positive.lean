module
public import Solution.FastBridge.MeanProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sign-sensitive bound on the coefficient of the principal solution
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}

namespace FastDriven
variable (hx : FastDriven p n l u V x f) (h : FastBox p l u V)
include hx h

theorem signed (hb : b ∈ Icc (1/100) (1/2)) (hT : x u 0 = 0) (hD : 0 ≤ D₀)
    (hf : ∀ t ∈ Icc l u, ‖Q (V t)‖*‖roll p (-p.h) b l x t‖ +
      Real.exp (b*(t-l))*f t 0 ≤ (b-1/1000)*D₀) :
    -D₀ ≤ x l 0 := by
  let φ := fun t => weightedField (-b) l x t 0
  have hy := Diffusion.weight hx (-b)
  have hc : ContinuousOn φ (Icc l u) := (coeffCL 0).continuous.comp_continuousOn hy.cont
  have he (r : ℝ) : φ r = Real.exp (b*(r-l))*x r 0 := by
    simp only [φ,weightedField,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,fieldWeight,neg_neg]
  have hu : -D₀ ≤ φ u := by rw [he,hT,mul_zero]; linarith
  have hd (r : ℝ) (hr : r ∈ Ioo l u) (hv : φ r < -D₀) :
      ∃ a ≤ 0, HasDerivAt φ a r := by
    refine ⟨_,?_,hy.ode r hr 0⟩
    have ht := Ioo_subset_Icc_self hr
    have hm := h.light _ ht
    have hq := mul_nonneg (productScale_nonneg p) (norm_nonneg (Q (V r)))
    unfold multSize at hm
    have hp : b-1/1000 ≤ b+V r 0 := by linarith [neg_le_abs (V r 0)]
    have h₁ := (abs_le.mp (mean_bound_center (n := n) h.hh h.length (V r) (x r))).2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (b*(r-l))).le
    have h₃ := hf r ht
    rw [roll_norm (show -p.h ≤ p.h by linarith [h.hh])] at h₃
    have h₄ := mul_le_mul_of_nonpos_right hp (hv.le.trans (neg_nonpos.mpr hD))
    have h₅ := mul_le_mul_of_nonneg_left hv.le (show 0 ≤ b-1/1000 by linarith [hb.1])
    rw [he] at h₄ h₅
    simp only [μ_zero,zero_add,neg_neg,weightedField,fieldWeight,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,lp.coeFn_add,Pi.add_apply]
    linarith only [h₂,h₃,h₄,h₅]
  have hh := terminal_floor hc hu hd (left_mem_Icc.mpr h.interval)
  simpa only [he,sub_self,mul_zero,Real.exp_zero,one_mul] using hh

theorem ratio_upper (hy : Principal p n l u V y) (hb : b ∈ Icc (1/100) (1/2))
    (hD : 0 ≤ D₀) (hf : ∀ t ∈ Icc l u,
      ‖Q (V t)‖*‖roll p (-p.h) b l (x-terminalRatio x y u • y) t‖ +
      Real.exp (b*(t-l))*f t 0 ≤ (b-1/1000)*D₀) :
    terminalRatio x y u ≤ x l 0 + D₀ := by
  have hh := (hy.subtract hx _).signed h hb (hy.matched x) hD hf
  rw [(hy.initial x _).2] at hh
  linarith

end FastDriven

end FoldManifolds

