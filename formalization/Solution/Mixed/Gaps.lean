module
public import Solution.Mixed.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isolation and location of the possible exceptional fast row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def slowRate (p : Data) (e : ℝ) (j : ℕ) := e*μ p j

def fastGap (p : Data) (e : ℝ) (j k : ℕ) := μ p k - slowRate p e j
def slowGap (p : Data) (e : ℝ) (j k : ℕ) := slowRate p e k - slowRate p e j
def bandWidth (p : Data) (e : ℝ) (j : ℕ) := (μ p 1 * e / 4) * j
def CloseFast (p : Data) (e : ℝ) (j k : ℕ) := |fastGap p e j k| < bandWidth p e j

variable {p : Data} {e : ℝ} {j k m : ℕ}

theorem bandWidth_pos (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j) :
    0 < bandWidth p e j := by
  have := μ_pos p hL (show 0 < 1 by decide)
  unfold bandWidth; positivity

theorem CloseFast.iff (hL : 0 < p.L) :
    CloseFast p e j k ↔ |(k:ℝ)^2 - e*(j:ℝ)^2| < e*j/4 := by
  have hm := μ_pos p hL (show 0 < 1 by decide)
  rw [CloseFast,fastGap,slowRate,bandWidth,μ_eq_mul_sq p k,μ_eq_mul_sq p j,
    ← mul_assoc e,← sub_mul,abs_mul,abs_of_pos hm,
    show μ p 1*e/4*j = e*j/4*μ p 1 by ring,mul_lt_mul_iff_left₀ hm]

theorem CloseFast.squares (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j)
    (h : CloseFast p e j k) : e*j^2/2 < (k:ℝ)^2 ∧ (k:ℝ)^2 < 2*e*j^2 := by
  obtain ⟨hu,hv⟩ := abs_lt.mp ((CloseFast.iff hL).mp h)
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hh := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ (j:ℝ)^2 by nlinarith) he.le
  constructor <;> linarith [show 0 < e*(j:ℝ) by positivity]

theorem CloseFast.remote (hL : 0 < p.L) (he : e ∈ Ioc 0 (1/16)) (hj : 0 < j)
    (h : CloseFast p e j k) : 2*k ≤ j := by
  have hl : (2*(k:ℝ))^2 ≤ (j:ℝ)^2 := by
    linarith [(h.squares hL he.1 hj).2,sq_nonneg (j:ℝ),mul_le_mul_of_nonneg_right he.2 (sq_nonneg (j:ℝ))]
  exact_mod_cast le_of_sq_le_sq hl (by positivity)

theorem CloseFast.lower (hL : 0 < p.L) (he : e ∈ Ioc 0 (1/16)) (hj : 0 < j)
    (h : CloseFast p e j k) : e*j < k := by
  have hs := (h.squares hL he.1 hj).1
  have he' : e^2 ≤ e/2 := by nlinarith [he.1,he.2]
  apply lt_of_mul_self_lt_mul_self₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right he' (sq_nonneg (j:ℝ))]

theorem CloseFast.unique (hL : 0 < p.L) (he : e ∈ Ioc 0 (1/16)) (hj : 0 < j)
    (h : CloseFast p e j k) (g : CloseFast p e j m) : k = m := by
  have hn {r s : ℕ} (hr : CloseFast p e j r) (hs : CloseFast p e j s) (hlt : r < s) : False := by
    have hs' : (r:ℝ)+1 ≤ s := by exact_mod_cast hlt
    have he' := hr.lower hL he hj
    have h₁ := abs_lt.mp ((CloseFast.iff hL).mp hr)
    have h₂ := abs_lt.mp ((CloseFast.iff hL).mp hs)
    nlinarith [h₁.1,h₂.2]
  exact le_antisymm (le_of_not_gt (hn g h)) (le_of_not_gt (hn h g))

theorem slowGap_separated (hL : 0 < p.L) (he : 0 < e) (hk : k ≠ j) :
    bandWidth p e j ≤ |slowGap p e j k| := by
  have hm := μ_pos p hL (show 0 < 1 by decide)
  have h : (j:ℝ) / 4 ≤ |(k:ℝ)^2 - (j:ℝ)^2| := by
    rcases lt_or_gt_of_ne hk with h|h
    · have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast h
      exact le_trans (by nlinarith) (neg_le_abs _)
    · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
      exact le_trans (by nlinarith) (le_abs_self _)
  rw [slowGap,slowRate,slowRate,μ_eq_mul_sq p k,μ_eq_mul_sq p j,← mul_sub,← sub_mul,
    abs_mul,abs_of_pos he,abs_mul,abs_of_pos hm]
  exact le_trans (le_of_eq (by unfold bandWidth; ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hm.le) he.le)


end FoldManifolds
