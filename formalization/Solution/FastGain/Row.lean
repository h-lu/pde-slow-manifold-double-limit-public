module
public import Solution.FastBridge.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise gain of two powers on interior heat rows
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
variable {ι δ₀ ι' T₀ T₁ : ℝ}

theorem Diffusion.forward_row (h : Diffusion ν l u x f) (hd : 0 < d)
    (hk : d ≤ ν j) (hB : 0 ≤ B) (hf : ∀ r ∈ Icc l u, |f r j| ≤ B)
    (ht : t ∈ Icc l u) (hl : l+1 ≤ t) :
    d*|x t j| ≤ |x l j|+B := by
  have hp : d ≤ Real.exp (ν j*(t-l)) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  have he : d*Real.exp (-ν j*(t-l)) ≤ 1 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact hp
  rw [h.between (left_mem_Icc.mpr h.order) ht j,response]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hd.le).trans ?_
  rw [mul_add,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc]
  refine add_le_add (mul_le_of_le_one_left (abs_nonneg _) he) ?_
  rw [mul_comm,← le_div_iff₀ hd,← Real.norm_eq_abs]
  refine norm_integral_decaying hd hB ?_
  rw [uIcc_of_le ht.1]
  intro r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hk) (sub_nonneg.mpr hr.2))) (hf _ ⟨hr.1,hr.2.trans ht.2⟩)
      (abs_nonneg _) (Real.exp_pos _).le

theorem Diffusion.row_gain (h : Diffusion (fun j => μ p j + -b) l u x f)
    (hπ : p.L = Real.pi) (hb : b ≤ 1/2)
    (hx : ∀ r ∈ Icc l u, ‖x r‖ ≤ A) (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ B)
    (ht : t ∈ Icc l u) (hl : l+1 ≤ t) (j : ℕ) :
    q p j*|x t j| ≤ 4*(A+B) := by
  have ha := (norm_nonneg _).trans (hx _ ht)
  have hc := (norm_nonneg _).trans (hf _ ht)
  rcases j.eq_zero_or_pos with rfl|hj
  · rw [q_zero,one_mul]
    exact ((coord_le _ _).trans (hx _ ht)).trans (by linarith)
  have hd := div_pos (q_pos p j) (by norm_num : (0:ℝ) < 4)
  have hn : q p j/4 ≤ μ p j + -b := by
    rw [q,μ_pi _ hπ]
    nlinarith [show (1:ℝ) ≤ j from Nat.one_le_cast.mpr hj]
  have hh := h.forward_row hd hn hc (fun _ hr => (coord_le _ _).trans (hf _ hr)) ht hl
  linarith only [hh,(coord_le _ j).trans (hx _ (left_mem_Icc.mpr h.order))]

end FoldManifolds

