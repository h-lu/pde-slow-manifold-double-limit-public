module
public import Solution.FastBridge.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform forced estimates in all observed norms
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

omit hx in
theorem loading (n : ℕ) (hi : i ∈ Icc (-p.h) p.h) (b : ℝ)
    (x f : ℝ → X) (ht : t ∈ Icc l u) :
    ‖roll p i b l (fun r => fastProduct p n (V r) (x r) + f r) t‖ ≤
      ‖roll p i b l x t‖/1000 + ‖roll p i b l f t‖ := by
  simp only [roll_norm hi.2,lower_add p hi.2]
  rw [mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left
    ((fastProduct_separate h.hh h.length hi _ _).trans
      ((mul_le_mul_of_nonneg_right (h.light _ ht) (norm_nonneg _)).trans_eq (by ring))) _))
        (Real.exp_pos _).le

theorem damped (hi : i ∈ Icc (-p.h) p.h) (hb : b ∈ Icc (1/100) (1/2))
    (hB : 0 ≤ B) (hf : ∀ r ∈ Icc l u, ‖roll p i b l f r‖ ≤ B) (ht : t ∈ Icc l u) :
    ‖roll p i b l x t‖ ≤ 2*(Real.exp (b*(u-l))*|x u 0| + ‖lower p i (Q (x l))‖ + 102*B) :=
  Diffusion.mixed_fast hx h.hπ hi.2 hb hB (fun _ hr =>
    (loading h n hi b x f hr).trans (add_le_add_right (hf _ hr) _)) ht

theorem principal (hy : Principal p n l u V y) (hi : i ∈ Icc (-p.h) p.h)
    (hb : b ∈ Icc (1/100) (1/2)) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Icc l u, ‖roll p i b l f r‖ ≤ B) (ht : t ∈ Icc l u) :
    ‖roll p i b l (x-terminalRatio x y u • y) t‖ ≤
      2*(‖lower p i (Q (x l))‖ + 102*B) := by
  simpa only [hy.matched x,abs_zero,mul_zero,zero_add,(hy.initial x _).1]
    using (hy.subtract hx (terminalRatio x y u)).damped h hi hb hB hf ht

theorem ratio (hy : Principal p n l u V y) (hi : i ∈ Icc (-p.h) p.h)
    (hb : b ∈ Icc (1/100) (1/2)) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Icc l u, ‖roll p i b l f r‖ ≤ B) :
    |x l 0-terminalRatio x y u| ≤ 2*(‖lower p i (Q (x l))‖ + 102*B) := by
  have hh := (coord_le _ 0).trans (hx.principal h hy hi hb hB hf (left_mem_Icc.mpr h.interval))
  rwa [roll_zero hi.2,sub_self,mul_zero,Real.exp_zero,one_mul,(hy.initial x _).2] at hh

end FastDriven

end FoldManifolds

