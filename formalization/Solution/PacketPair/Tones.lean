module
public import Solution.PacketPair.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two real amplitudes with a prescribed signed product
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

def toneSign (r : ℝ) := if 0 ≤ r then (1:ℝ) else -1

def twoTone (k j : ℕ) (r : ℝ) :=
  Real.sqrt |r| • axis (k+j) + (toneSign r*Real.sqrt |r|) • axis k

theorem twoTone_square (k j : ℕ) (r : ℝ) : ‖twoTone k j r‖^2 ≤ 4*|r| := by
  have ht := norm_add_le (Real.sqrt |r| • axis (k+j)) ((toneSign r*Real.sqrt |r|) • axis k)
  rw [norm_smul,norm_smul,norm_axis,norm_axis,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_one,mul_one] at ht
  have hb : |toneSign r| ≤ 1 := by
    unfold toneSign
    split <;> simp
  have hl : ‖twoTone k j r‖ ≤ 2*Real.sqrt |r| :=
    ht.trans (by linarith [mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg |r|)])
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]; norm_num)

theorem twoTone_tail (hi : i₀ < k) (j : ℕ) (r : ℝ) :
    twoTone k j r i₀ = 0 := by
  rw [twoTone,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,
    Pi.smul_apply,axis_apply,axis_apply,ite_eq_right hi.ne,ite_eq_right (show i₀ ≠ k+j by omega),
    smul_zero,smul_zero,add_zero]

theorem tone_product (r : ℝ) : Real.sqrt |r| * (toneSign r*Real.sqrt |r|) = r := by
  rw [mul_left_comm,Real.mul_self_sqrt (abs_nonneg _)]
  unfold toneSign
  split
  · next hr => rw [one_mul,abs_of_nonneg hr]
  · next hr => rw [neg_one_mul,abs_of_neg (lt_of_not_ge hr),neg_neg]

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem form_tones (j k m n l : ℕ) (r s : ℝ) :
    pulseForm p e a j (twoTone k m r) (twoTone n l s) =
      Real.sqrt |r| *Real.sqrt |s| *pulseForm p e a j (axis (k+m)) (axis (n+l)) +
      Real.sqrt |r| *(toneSign s*Real.sqrt |s|)*pulseForm p e a j (axis (k+m)) (axis n) +
      ((toneSign r*Real.sqrt |r|)*Real.sqrt |s| *pulseForm p e a j (axis k) (axis (n+l)) +
      (toneSign r*Real.sqrt |r|)*(toneSign s*Real.sqrt |s|)*pulseForm p e a j (axis k) (axis n)) := by
  have ha (x y z : X) : pulseForm p e a j x (y+z) =
      pulseForm p e a j x y + pulseForm p e a j x z := by
    rw [pulseForm_comm,h.form_add,pulseForm_comm y,pulseForm_comm z]
  rw [twoTone,twoTone,h.form_add,ha,ha,h.form_scale,h.form_scale,h.form_scale,h.form_scale]

theorem form_disjoint (hk : k+m+j < n) (r s : ℝ) (l : ℕ) :
    pulseForm p e a j (twoTone k m r) (twoTone n l s) = 0 := by
  have hz (x y : ℕ) (hxy : x+j < y) : pulseForm p e a j (axis x) (axis y) = 0 :=
    h.form_far (by omega) (by unfold beat; omega)
  rw [h.form_tones,hz (k+m) (n+l) (by omega),hz (k+m) n hk,hz k (n+l) (by omega),
    hz k n (by omega)]
  simp

theorem form_one (hj : j < k) (m : ℕ) (r : ℝ) :
    pulseForm p e a j (twoTone k m r) (twoTone k m r) =
      if j = m ∧ j ≠ 0 then r*beatGain p e a k m else 0 := by
  rw [h.form_tones,h.form_self (show j < k+m by omega),h.form_self hj,
    pulseForm_comm (axis k) (axis (k+m)),mul_comm (toneSign r*Real.sqrt |r|),
    tone_product,mul_zero,mul_zero,zero_add,add_zero]
  split
  · next hx =>
    obtain ⟨rfl,hj'⟩ := hx
    rw [h.form_axes (Nat.pos_of_ne_zero hj'),beatGain]
    ring
  · next hx =>
    rcases j.eq_zero_or_pos with rfl|hj'
    · simp [pulseForm_zero]
    rw [h.form_far (show j < k+m+k by omega) (by unfold beat; omega)]
    simp

end SlowBox

end FoldManifolds
