module
public import Solution.WeakInput.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sharp physical error in the starting labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}
variable {v₂ : W} {K₀ : ℝ} {k' : Critical}

theorem block_floor (h : 0 < m) (hn : m ≤ n) :
    m*(n/m) ≤ n ∧ n ≤ (2*m)*(n/m) := by
  have h₁ := Nat.div_add_mod n m
  have h₂ := Nat.mod_lt n h
  have h₃ := Nat.mul_le_mul_left m ((Nat.le_div_iff_mul_le h).mpr
    (show 1*m ≤ n by simpa using hn))
  rw [mul_one] at h₃
  rw [mul_assoc]
  exact ⟨Nat.mul_div_le _ _,by omega⟩

theorem block_power (hh : 1/2 < p.h) (hk : 0 < k₀) (hn : 0 < n)
    (hb : n ≤ (2*m)*k₀) :
    (k₀:ℝ)^(-(2*p.h+2)) ≤ (2*(m:ℝ))^(2*p.h+2)*(n:ℝ)^(-(2*p.h+2)) := by
  have hx := Nat.cast_pos (α := ℝ) |>.mpr hk
  have hy := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [Real.rpow_neg hx.le,Real.rpow_neg hy.le,← div_eq_mul_inv,le_div_iff₀
    (Real.rpow_pos_of_pos hy _),inv_mul_le_iff₀ (Real.rpow_pos_of_pos hx _),
    ← Real.mul_rpow hx.le (by positivity)]
  rw [mul_comm (k₀:ℝ)]
  exact Real.rpow_le_rpow hy.le (by exact_mod_cast hb) (by linarith)

theorem InputPair.physical_labels (h : InputPair p l n K b C e E₀ c (-p.h) S w v₀ v₁)
    (hn : inputBlock p * J p e ≤ n) :
    ‖low p e v₀-low p e v₁‖ ≤ labelPrice p l b C e E₀*(n:ℝ)^(-(2*p.h+2)) := by
  have hm := inputBlock_pos p
  have hj := J_pos p e
  have hk : J p e ≤ n / inputBlock p := (Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])
  have hn' := (Nat.mul_le_mul_left (inputBlock p) hj).trans hn
  change inputBlock p * 1 ≤ n at hn'
  rw [mul_one] at hn'
  obtain ⟨ha,hb⟩ := block_floor hm hn'
  have hh := h.domain.order
  have hp := input_weight hh e v₀ v₁
  have hv := (labelDist_mono (by linarith : -p.h ≤ p.h) hj hk v₀ v₁).trans
    (h.iteration (inputDepth p) hk ha)
  rw [inputDepth_power hh] at hv
  have ht := block_power hh (hj.trans_le hk) (hm.trans_le hn') hb
  have hr := q_pos p (J p e)
  refine hp.trans ((mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left ht
    (pow_nonneg (zero_le_one.trans h.price_one) _))) (by positivity)).trans_eq ?_)
  unfold labelPrice
  ring

end FoldManifolds
