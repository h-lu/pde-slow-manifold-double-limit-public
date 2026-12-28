module
public import Solution.SlowSquare.Endpoints
public import Solution.Entry.Short
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of the starting block from weak Fourier data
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

theorem block_norm (hn : 0 < n) (hv : P n v = v) (h : ∀ j < n, |v j| ≤ A) :
    ‖v‖ ≤ (n:ℝ)*A := by
  calc
    ‖v‖ = ‖∑ j ∈ Finset.range n, v j • axis j‖ := congrArg norm (hv.symm.trans (P_sum hn v))
    _ ≤ ∑ _j ∈ Finset.range n, A := (norm_sum_le _ _).trans (Finset.sum_le_sum
      (fun j hj => by simpa [norm_smul] using h j (Finset.mem_range.mp hj)))
    _ = _ := by simp

def shortHeat (p : Data) (e : ℝ) := fieldHeat (slowRate p e) (-past p e)

theorem shortHeat_coord (h : SlowBox p e a) (x : X) (j : ℕ) :
    shortHeat p e x j = Real.exp (slowRate p e j*past p e) * x j := by
  rw [shortHeat,fieldHeat_apply (slowRate_nonneg p h.he.1.le)
    (neg_nonneg.mpr (past_bounds p h.hh e).2.le),neg_mul_neg]

theorem shortHeat_gain (h : SlowBox p e a) (hπ : p.L = Real.pi)
    (j : ℕ) (hj : j < J p e) :
    1 ≤ Real.exp 1 * Real.exp (slowRate p e j * past p e) := by
  have hx := neg_nonneg.mpr (past_bounds p h.hh e).2.le
  have h₁ : slowRate p e j ≤ (J p e:ℝ)^2 :=
    (mul_le_of_le_one_left (μ_nonneg p j) h.one).trans
      ((μ_mono p hj.le).trans_eq (μ_pi p hπ _))
  have hh := (mul_le_mul_of_nonneg_left h₁ hx).trans ((past_estimate h.hh e).trans
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (J_pos p e))))
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith only [hh]

def weakBlockGain (p : Data) (e : ℝ) :=
  (J p e:ℝ) * (Real.exp 1 * (q p (J p e))^p.h)

theorem weakBlockGain_pos (p : Data) (e : ℝ) : 0 < weakBlockGain p e := by
  have ht := q_pos p (J p e)
  have hp := J_pos p e
  unfold weakBlockGain
  positivity

theorem weakBlockGain_bound (h : SlowBox p e a) (hπ : p.L = Real.pi) (hv : P (J p e) v = v)
    (hx : ∀ j < J p e, |(q p j)^(-p.h)*shortHeat p e v j| ≤ A) :
    ‖v‖ ≤ weakBlockGain p e*A := by
  rw [weakBlockGain,mul_assoc]
  apply block_norm (J_pos _ _) hv
  intro j hj
  have hc := q_pos p j
  have hb := hx j hj
  rw [shortHeat_coord h,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hc _),Real.rpow_neg hc.le,← div_eq_inv_mul] at hb
  have ht := (div_le_iff₀ (Real.rpow_pos_of_pos hc _)).mp hb
  have hn := (abs_nonneg _).trans (hx j hj)
  have hw := ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc.le (q_mono p hj.le) (by linarith [h.hh] : 0 ≤ p.h)) hn)
  refine (le_mul_of_one_le_left (abs_nonneg (v j)) (shortHeat_gain h hπ j hj)).trans ?_
  rw [mul_assoc,mul_assoc,mul_comm ((q p (J p e))^p.h)]
  exact mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le

end FoldManifolds
