module
public import Solution.FastBridge.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifting the heat equation and estimating the terminal mean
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

theorem Diffusion.scaled (h : Diffusion ν l u x f) (c : ℝ) :
    Diffusion ν l u (c • x) (c • f) := by
  refine ⟨h.order,h.cont.const_smul c,h.load.const_smul c,fun t ht j => ?_⟩
  simp only [Pi.smul_apply,lp.coeFn_smul,smul_eq_mul]
  rw [mul_left_comm,← mul_add]
  exact (h.ode t ht j).const_mul c

theorem roll_zero (hi : i ≤ p.h) (b l : ℝ) (x : ℝ → X) (t : ℝ) :
    roll p i b l x t 0 = Real.exp (b*(t-l)) * x t 0 := by
  rw [roll_coord hi,q_zero,Real.one_rpow,one_mul]

theorem roll_norm (hi : i ≤ p.h) (b l : ℝ) (x : ℝ → X) (t : ℝ) :
    ‖FoldManifolds.roll p i b l x t‖ = Real.exp (b*(t-l)) * ‖lower p i (x t)‖ := by
  rw [roll,Function.comp_apply,weightedField,lower_smul hi,norm_smul,Real.norm_eq_abs,
    abs_of_pos (fieldWeight_pos _ _ _),fieldWeight,neg_neg]

theorem Diffusion.mixed_fast (h : Diffusion (μ p) l u x f) (hπ : p.L = Real.pi)
    (hi : i ≤ p.h) (hb : b ∈ Icc (1/100) (1/2)) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Icc l u, ‖FoldManifolds.roll p i b l f r‖ ≤ ‖FoldManifolds.roll p i b l x r‖/1000+B)
    (ht : t ∈ Icc l u) : ‖FoldManifolds.roll p i b l x t‖ ≤
    2*(Real.exp (b*(u-l))*|x u 0| + ‖lower p i (Q (x l))‖ + 102*B) := by
  have hx := (h.roll hi b).mixed_peak (shifted_fast_gap hπ hb) hB hf ht
  rwa [roll_zero hi,abs_mul,abs_of_pos (Real.exp_pos _),roll_start,← lower_Q hi] at hx

theorem Diffusion.at_top (h : Diffusion (μ p) l u x f) (hπ : p.L = Real.pi)
    (hq : Q (x l) = 0) (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ ‖x r‖/1000)
    (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ 2 * Real.exp ((u-t)/100) * |x u 0| := by
  have hh := h.mixed_fast hπ le_rfl (b := 1/100) ⟨le_rfl,by norm_num⟩ (B := 0)
    le_rfl (fun r hr => by
      rw [roll_norm le_rfl,roll_norm le_rfl,lower_self,lower_self,add_zero,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hf _ hr) (Real.exp_pos _).le) ht
  rw [roll_norm le_rfl,lower_self,lower_self,hq,norm_zero,add_zero,mul_zero,add_zero] at hh
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (1/100*(t-l)))).mp
  refine hh.trans_eq ?_
  rw [← mul_assoc,← mul_assoc,mul_left_comm (Real.exp _) 2,← Real.exp_add]
  rw [show (1:ℝ)/100*(t-l)+(u-t)/100 = 1/100*(u-l) by ring]

end FoldManifolds
