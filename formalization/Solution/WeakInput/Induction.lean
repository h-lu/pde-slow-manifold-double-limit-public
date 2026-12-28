module
public import Solution.WeakInput.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iteration on nested frequency bands without loss in the final exponent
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

namespace InputPair
variable (q : InputPair p l n K b C e E₀ c i S w v₀ v₁)
include q


theorem iteration (s : ℕ) (hk : J p e ≤ k₀) (hn : 2^(s+1)*k₀ ≤ n) :
    labelDist p i k₀ v₀ v₁ ≤ inputPrice p l b C e E₀ ^ (s+1) * (k₀:ℝ)^blockPower p i s := by
  induction s generalizing k₀ with
  | zero =>
    have hr := q.price
    rw [blockPower,Nat.cast_zero,neg_zero,zero_mul,max_eq_right (by linarith [q.order.2]),
      Real.rpow_zero,mul_one,pow_one]
    refine (labelDist_le q.order.2 _ _ _).trans ((norm_sub_le _ _).trans ?_)
    linarith only [q.initial.mem.2,q.limit.mem.2,hr]
  | succ s ih =>
    let U := inputPrice p l b C e E₀
    let D := discardBound p l b C e E₀
    have hU : 1 ≤ U := q.price_one
    have hu := zero_lt_one.trans_le hU
    have hD : 0 ≤ D := q.bound_pos
    have h₀ := (J_pos p e).trans_le hk
    have h₁ := Nat.cast_pos (α := ℝ) |>.mpr h₀
    have h₂ : (k₀:ℝ) ≤ ↑(2*k₀) := Nat.cast_le.mpr (by omega)
    have hv : 2^(s+1)*(2*k₀) ≤ n := by rwa [← mul_assoc,← pow_succ]
    have hc := (ih (k₀ := 2*k₀) (by omega) hv).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h₁ h₂ (blockPower_neg q.domain.order q.order.2 s))
      (pow_nonneg hu.le _))
    have ht : 2*(2*k₀) ≤ n :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : s+1 ≠ 0) 2)) hv
    have hh : 1 ≤ (k₀:ℝ) := Nat.one_le_cast.mpr h₀
    let X := U^(s+1) * (k₀:ℝ)^blockPower p i (s+1)
    have hx : 0 ≤ X := by unfold X; positivity
    have hp : E₀*logLoss p k₀*labelDist p i (2*k₀) v₀ v₁ ≤ E₀*lossFactor p*X := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (logLoss_save q.domain.order h₀)
        q.cost) hc (norm_nonneg _) ((mul_nonneg q.cost (logLoss_pos p h₀).le).trans
          (mul_le_mul_of_nonneg_left (logLoss_save q.domain.order h₀) q.cost))).trans ?_
      have hy := Real.rpow_le_rpow_of_exponent_le hh (blockPower_succ q.domain.order i s)
      rw [Real.rpow_add h₁] at hy
      have ha : 0 ≤ lossFactor p := by
        have := half_pos (deltaH_pos p q.domain.order)
        unfold lossFactor; positivity
      unfold X U
      linarith only [mul_le_mul_of_nonneg_left hy
        (mul_nonneg (mul_nonneg q.cost ha) (pow_nonneg hu.le (s+1)))]
    have hd : D*(↑(2*k₀) : ℝ)^(i-p.h-2) ≤ D*X := by
      apply mul_le_mul_of_nonneg_left _ hD
      exact (Real.rpow_le_rpow_of_nonpos h₁ h₂ (by linarith [q.order.2] : i-p.h-2 ≤ 0)).trans
        ((Real.rpow_le_rpow_of_exponent_le hh (le_max_left _ _)).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hU)))
    refine (q.restore hk le_rfl ht).trans ((mul_le_mul_of_nonneg_left (add_le_add hp hd)
      zero_le_two).trans ?_)
    have hb : 2*(E₀*lossFactor p+D) ≤ U :=
      le_add_of_nonneg_left (show 0 ≤ 1+2*p.r by linarith [q.radius])
    rw [pow_succ _ (s+1)]
    unfold X at hx ⊢
    unfold U at hx hb ⊢
    linarith only [mul_le_mul_of_nonneg_right hb hx]

end InputPair

end FoldManifolds
