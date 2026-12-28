module
public import Solution.PacketPair.Tones
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribing a low coefficient at the negative starting time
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

def toneTarget (p : Data) (e a : ℝ) (v : X) (k j : ℕ) :=
  shortHeat p e v j / beatGain p e a k j

def tone (p : Data) (e a : ℝ) (v : X) (k j : ℕ) :=
  twoTone k j (toneTarget p e a v k j)

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem gain_positive (hπ : p.L = Real.pi) (ha : 0 < a) (hj : j ≤ k) (hk : 0 < k)
    (ht : 1 ≤ (e*(k:ℝ)^2)*last p e) : 0 < beatGain p e a k j := by
  have he := h.he.1
  have hq := q_pos p (k+j)
  exact lt_of_lt_of_le (by positivity) (h.gain_floor hπ hj hk ht)

theorem tone_value (hπ : p.L = Real.pi) (ha : 0 < a) (hj : j < k) (hm : m < k)
    (ht : 1 ≤ (e*(k:ℝ)^2)*last p e) (hv : v 0 = 0) :
    pulseForm p e a j (tone p e a v k m) (tone p e a v k m) =
      if m = j then shortHeat p e v j else 0 := by
  rw [tone,h.form_one hj]
  by_cases h₀ : m = j
  · subst m
    rw [ite_eq_left rfl]
    rcases j.eq_zero_or_pos with rfl|hj'
    · rw [shortHeat_coord h,hv,mul_zero,ite_eq_right (by simp)]
    rw [ite_eq_left ⟨rfl,hj'.ne'⟩,toneTarget,div_mul_cancel₀ _
      (h.gain_positive hπ ha hj.le (by omega) ht).ne']
  rw [ite_eq_right h₀,ite_eq_right (fun he => h₀ he.1.symm)]

theorem tone_bound (hπ : p.L = Real.pi) (ha : 0 < a) (hj : j < k)
    (ht : 1 ≤ (e*(k:ℝ)^2)*last p e) (v : X) :
    ‖tone p e a v k j‖^2 ≤ 16 * (q p (k+j))^p.h * ((k+j:ℕ):ℝ)^2 * ‖v‖ / a := by
  have hk : 0 < k := by omega
  have he := h.he.1
  have hq := q_pos p (k+j)
  have hg := h.gain_floor hπ hj.le hk ht
  have hh := h.gain_positive hπ ha hj.le hk ht
  have hv : |shortHeat p e v j| ≤ ‖v‖ := by
    rw [shortHeat_coord h,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (slowRate_nonneg p he.le _) (past_bounds p h.hh e).2.le))).trans
        (coord_le _ _)
  refine (twoTone_square _ _ _).trans ?_
  rw [toneTarget,abs_div,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (div_le_div₀ (norm_nonneg v) hv (by positivity) hg) zero_le_four).trans ?_
  rw [Real.rpow_neg hq.le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h.one (norm_nonneg v)]

end SlowBox

end FoldManifolds
