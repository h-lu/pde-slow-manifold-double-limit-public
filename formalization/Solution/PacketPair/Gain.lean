module
public import Solution.PacketPair.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bound on the integrated difference frequency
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

theorem finite_exp_lower (ha : 0 < a) (hu : 1 ≤ a*u) :
    1/(2*a) ≤ ∫ t in (0:ℝ)..u, Real.exp (-a*t) := by
  have hp (r : ℝ) : HasDerivAt (fun t => -(1/a)*Real.exp (-a*t)) (Real.exp (-a*r)) r := by
    simpa only [sub_zero,neg_mul_neg,mul_one_div_cancel ha.ne',one_mul]
      using exp_primitive (-a) (-(1/a)) 0 r
  have hc : Continuous (fun t => Real.exp (-a*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t)
    (hc.intervalIntegrable _ _),mul_zero,Real.exp_zero,mul_one,neg_mul a u,Real.exp_neg]
  field_simp
  linarith [Real.add_one_le_exp (a*u)]

def beatGain (p : Data) (e a : ℝ) (k j : ℕ) :=
  2 * (a*pairWeight p (k+j) k j*pulseIntegral p e j (k+j) k)

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem pair_decay (hπ : p.L = Real.pi) (hk : j ≤ k) :
    pairDecay p e j (k+j) k ∈
    Icc (e*(k:ℝ)^2) (2*e*((k+j:ℕ):ℝ)^2) := by
  have h₀ := slowRate_mono p h.he.1.le hk
  have h₁ := slowRate_mono p h.he.1.le (Nat.le_add_right k j)
  have h₂ := slowRate_nonneg p h.he.1.le j
  have h₃ : e*(k:ℝ)^2 = slowRate p e k := by rw [slowRate,μ_pi _ hπ]
  have h₄ : 2*e*((k+j:ℕ):ℝ)^2 = 2*slowRate p e (k+j) := by rw [slowRate,μ_pi _ hπ,mul_assoc]
  rw [h₃,h₄,pairDecay]
  constructor <;> linarith

theorem integral_floor (hπ : p.L = Real.pi) (hj : j ≤ k) (hk : 0 < k)
    (ht : 1 ≤ (e*(k:ℝ)^2)*last p e) :
    1/(4*e*((k+j:ℕ):ℝ)^2) ≤ pulseIntegral p e j (k+j) k := by
  have hg := h.pair_decay hπ hj
  have ha := lt_of_lt_of_le (mul_pos h.he.1 (sq_pos_of_pos (Nat.cast_pos.mpr hk))) hg.1
  refine le_trans ?_ (finite_exp_lower ha (ht.trans (mul_le_mul_of_nonneg_right hg.1 h.last_nn)))
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hg.2])

theorem gain_floor (hπ : p.L = Real.pi) (hj : j ≤ k) (hk : 0 < k)
    (ht : 1 ≤ (e*(k:ℝ)^2)*last p e) :
    a * (q p (k+j))^(-p.h) * (1/(4*e*((k+j:ℕ):ℝ)^2)) ≤ beatGain p e a k j := by
  have hh := pairWeight_floor h.hh h.hL hk (Nat.le_add_right k j)
  rw [show beat (k+j) k = j by unfold beat; omega,waveWeight,
    ← Real.rpow_mul_natCast (q_pos _ _).le,show (-p.h/2)*(↑(2:ℕ):ℝ) = -p.h by norm_num] at hh
  have hn := Real.rpow_pos_of_pos (q_pos p (k+j)) (-p.h)
  have he := h.he.1
  have hi := h.ha
  rw [beatGain,← mul_assoc]
  exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hh hi])
    (h.integral_floor hπ hj hk ht) (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left hh hi,mul_nonneg hi hn.le])

end SlowBox

end FoldManifolds
