module
public import Solution.FastBridge.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtracting one homogeneous solution with the same terminal mean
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

namespace Principal
variable (h : Principal p n l u V y)
include h

theorem estimate (ht : t ∈ Icc l u) :
    ‖y t‖ ≤ 2*Real.exp ((u-t)/100)*|y u 0| := by
  apply Diffusion.at_top h.law h.box.hπ (by rw [h.start,Q_flat]) _ ht
  intro r hr
  simpa using h.box.mult n hr (y r)

theorem lower : 1 ≤ 2*Real.exp ((u-l)/100)*|y u 0| := by
  simpa only [h.start,norm_flat,abs_one] using h.estimate (left_mem_Icc.mpr h.box.interval)

theorem nonzero : y u 0 ≠ 0 := by
  intro he
  have hx := h.lower
  rw [he,abs_zero,mul_zero] at hx
  exact one_pos.not_ge hx

theorem inverse : |(y u 0)⁻¹| ≤ 2*Real.exp ((u-l)/100) := by
  rw [abs_inv,← one_div,div_le_iff₀ (abs_pos.mpr h.nonzero)]
  exact h.lower

theorem output : ‖(y u 0)⁻¹ • y u‖ ≤ 2 := by
  have hg := h.estimate (right_mem_Icc.mpr h.box.interval)
  rw [sub_self,zero_div,Real.exp_zero,mul_one] at hg
  rwa [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr h.nonzero),
    mul_comm _ (2:ℝ)]

theorem matched (x : ℝ → X) :
    (x-terminalRatio x y u • y) u 0 = 0 := by
  rw [Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,Pi.smul_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,terminalRatio,div_mul_cancel₀ _ h.nonzero,sub_self]

theorem initial (x : ℝ → X) (b : ℝ) :
    Q ((x-b • y) l) = Q (x l) ∧ (x-b • y) l 0 = x l 0 - b := by
  rw [Pi.sub_apply,Pi.smul_apply,h.start,Q_sub,Q_smul,Q_flat,smul_zero,sub_zero,
    lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,flat_apply,ite_eq_left rfl,
    mul_one]
  exact ⟨rfl,rfl⟩

theorem subtract (hx : FastDriven p n l u V x f) (b : ℝ) :
    FastDriven p n l u V (x-b • y) f := by
  refine Diffusion.congr (Diffusion.sub hx (Diffusion.scaled h.law b)) (fun _ _ => rfl) ?_
  intro t _
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,add_zero,
    fastProduct_sub_right h.box.hh h.box.length,fastProduct_scale h.box.hh h.box.length]
  exact sub_add_eq_add_sub _ _ _

end Principal

end FoldManifolds

