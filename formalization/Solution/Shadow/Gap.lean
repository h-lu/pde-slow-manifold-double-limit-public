module
public import Solution.Strip.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A slow spectral gap of order square root of epsilon independent of the rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}

def gapUnit (p : Data) (a : ℝ) := Real.sqrt (a*μ p 1) / 2

structure ShadowGap (p : Data) (e a α : ℝ) : Prop where
  entry : 0 < e
  scale : 0 < a
  unit : 0 < gapUnit p a
  low : a/2 ≤ α
  high : α ≤ 4*a
  gap : ∀ j, gapUnit p a * Real.sqrt e ≤ |e * μ p j - α|

theorem gapUnit_pos (hL : 0 < p.L) (ha : 0 < a) : 0 < gapUnit p a :=
  half_pos (Real.sqrt_pos.mpr (mul_pos ha (μ_pos p hL (by decide))))

theorem slow_adjacent_gap (hL : 0 < p.L) (ha : 0 < a) (he : 0 < e)
    (hi : a ≤ e*μ p (i+1)) :
    2 * (gapUnit p a*Real.sqrt e) ≤ e*μ p (i+1) - e*μ p i := by
  have hb := μ_pos p hL (show 0 < 1 by decide)
  have hn : 0 ≤ (i:ℝ) := by positivity
  rw [μ_eq_mul_sq p (i+1),μ_eq_mul_sq p i,Nat.cast_add,Nat.cast_one]
  rw [μ_eq_mul_sq p (i+1),Nat.cast_add,Nat.cast_one] at hi
  have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ μ p 1 * e by positivity)
  have h₁ : Real.sqrt (a*μ p 1)*Real.sqrt e ≤ e*((i:ℝ)+1)*μ p 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt he.le]
    linarith only [hh]
  have h₂ := mul_nonneg he.le (mul_nonneg hn hb.le)
  unfold gapUnit
  linarith only [h₁,h₂]

theorem shadow_gap (hL : 0 < p.L) (ha : 0 < a) (he : 0 < e) (hs : e*μ p 1 ≤ a) :
    ∃ α, ShadowGap p e a α := by
  have hb := μ_pos p hL (show 0 < 1 by decide)
  have h₀ : ∃ j : ℕ, a < e*μ p j := by
    obtain ⟨j,hj⟩ := exists_nat_gt (a/(e*μ p 1)+1)
    have ht : 1 < (j:ℝ) := by linarith [show 0 < a/(e*μ p 1) by positivity]
    refine ⟨j,?_⟩
    rw [μ_eq_mul_sq]
    have hh := (div_lt_iff₀ (by positivity : 0 < e*μ p 1)).mp
      (show a/(e*μ p 1) < (j:ℝ)^2 by nlinarith)
    linarith only [hh]
  have h₁ := Nat.find_spec h₀
  have h₂ : 1 < Nat.find h₀ := lt_of_not_ge fun hn =>
    h₁.not_ge ((mul_le_mul_of_nonneg_left (μ_mono p hn) he.le).trans hs)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (zero_lt_one.trans h₂))
  rw [hi] at h₁ h₂
  have h₃ : e*μ p i ≤ a := le_of_not_gt (Nat.find_min h₀ (show i < Nat.find h₀ by omega))
  have h₄ : e*μ p (i+1) ≤ 4*a := by
    have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    rw [μ_eq_mul_sq p (i+1),Nat.cast_add,Nat.cast_one]
    rw [μ_eq_mul_sq p i] at h₃
    have hh := mul_le_mul_of_nonneg_right
      (show ((i:ℝ)+1)^2 ≤ 4*(i:ℝ)^2 by nlinarith) (mul_nonneg he.le hb.le)
    linarith only [hh,h₃]
  have h₅ := slow_adjacent_gap hL ha he h₁.le
  refine ⟨(e*μ p i + e*μ p (i+1))/2,he,ha,gapUnit_pos hL ha,
    by linarith [mul_nonneg he.le (μ_nonneg p i)],by linarith,fun j => ?_⟩
  rcases le_or_gt j i with hj|hj
  · refine le_trans ?_ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left (μ_mono p hj) he.le]
  · refine le_trans ?_ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left (μ_mono p (show i+1 ≤ j by omega)) he.le]

end FoldManifolds

