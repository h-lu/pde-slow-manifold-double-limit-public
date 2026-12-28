module
public import Solution.PacketBand.Return
public import Solution.Waves.Cone
public import Solution.Damping.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse estimates for a scalar end condition and a one-sided source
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

theorem terminal_floor (hc : ContinuousOn φ (Icc l u)) (hu : -B ≤ φ u)
    (hd : ∀ t ∈ Ioo l u, φ t < -B → ∃ a ≤ 0, HasDerivAt φ a t)
    (ht : t ∈ Icc l u) : -B ≤ φ t := by
  let χ := fun t => -B - φ (-t)
  have hχ : ContinuousOn χ (Icc (-u) (-l)) :=
    continuousOn_const.sub (hc.comp continuousOn_id.neg
      (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩))
  have h₀ : χ (-u) ≤ 0 := by simp only [χ,neg_neg]; linarith
  have hv (t : ℝ) (ht : t ∈ Ioo (-u) (-l)) (h : 0 < χ t) :
      ∃ a ≤ 0, HasDerivAt χ a t := by
    obtain ⟨a,ha,h'⟩ := hd (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ (sub_pos.mp h)
    refine ⟨a,ha,?_⟩
    simpa using (h'.comp t (hasDerivAt_id' t).neg).const_sub (-B)
  have hh := nonpos_of_deriv_on_positive hχ h₀ hv
    (show -t ∈ Icc (-u) (-l) from ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩)
  simpa only [χ,neg_neg,sub_nonpos] using hh

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem reverse_row (hd : 0 < d) (hk : ν j ≤ -d) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Icc l u, |f r j| ≤ B) (ht : t ∈ Icc l u) :
    |x t j| ≤ |x u j| + B/d := by
  rw [h.between (right_mem_Icc.mpr h.order) ht j,response]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr ht.2)))
  rw [← Real.norm_eq_abs]
  refine norm_integral_decaying hd hB ?_
  rw [uIcc_of_ge ht.2]
  intro r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonpos (sub_nonpos.mpr hr.1),
    mul_neg]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hr.1])) (hf _ ⟨ht.1.trans hr.1,hr.2⟩)
    (abs_nonneg _) (Real.exp_pos _).le

end Diffusion

end FoldManifolds
