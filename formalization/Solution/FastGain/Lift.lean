module
public import Solution.FastGain.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interior gain of one Sobolev order, uniformly in the truncation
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

def unitWeightsX (p : Data) := weights {p with h := 1}

theorem unitWeightsX_apply (hπ : p.L = Real.pi) (j : ℕ) :
    unitWeightsX p j = (q p j)^(-(1:ℝ)/2) :=
  weights_apply {p with h := 1} (by norm_num) (show 0 < p.L by rw [hπ]; exact Real.pi_pos) j

theorem roll_raise (hi : i ≤ p.h) (hs : s ≤ min p.h (i+1)) (hπ : p.L = Real.pi)
    (ha : 0 ≤ A) (h : ∀ j, q p j*|roll p i b l x t j| ≤ A) :
    ‖roll p s b l x t‖ ≤ A*‖unitWeightsX p‖ := by
  apply norm_le_of_coords_mul ha
  intro j
  have hq := q_pos p j
  have he : roll p s b l x t j =
      (q p j)^((s-i)/2)*roll p i b l x t j := by
    rw [roll_coord hi,roll_coord (le_min_iff.mp hs).1,← mul_assoc ((q p j)^((s-i)/2)),
      ← Real.rpow_add hq,show (s-i)/2+(i-p.h)/2 = (s-p.h)/2 by ring]
  have hm := Real.rpow_le_rpow_of_exponent_le (one_le_q p j)
    (show (s-i)/2 ≤ 1+ -(1:ℝ)/2 by linarith [(le_min_iff.mp hs).2])
  rw [Real.rpow_add hq,Real.rpow_one] at hm
  rw [he,abs_mul,unitWeightsX_apply hπ,abs_of_pos (Real.rpow_pos_of_pos hq _),
    abs_of_pos (Real.rpow_pos_of_pos hq _)]
  refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h j) (Real.rpow_pos_of_pos hq _).le

theorem fast_raise (h : Diffusion (μ p) l u x f) (hπ : p.L = Real.pi)
    (hb : b ≤ 1/2) (hi : i ≤ p.h) (hs : s ≤ min p.h (i+1)) (hr : r ∈ Icc l u)
    (hx : ∀ τ ∈ Icc r u, ‖roll p i b l x τ‖ ≤ A)
    (hf : ∀ τ ∈ Icc r u, ‖roll p i b l f τ‖ ≤ B)
    (ht : t ∈ Icc (r+1) u) :
    ‖roll p s b l x t‖ ≤ 4*(A+B)*‖unitWeightsX p‖ := by
  have hh := ((h.roll hi b).restrict hr.1 hr.2 le_rfl).row_gain hπ hb hx hf
    (show t ∈ Icc r u from ⟨by linarith [ht.1],ht.2⟩) ht.1
  exact roll_raise hi hs hπ (mul_nonneg (by norm_num) (add_nonneg
    ((norm_nonneg _).trans (hx _ (left_mem_Icc.mpr hr.2)))
    ((norm_nonneg _).trans (hf _ (left_mem_Icc.mpr hr.2))))) hh

end FoldManifolds
