module
public import Solution.WeakInput.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform power saving from the logarithmic tail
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

def blockPower (p : Data) (i : ℝ) (s : ℕ) :=
  max (i-p.h-2) (-(s:ℝ)*(deltaH p/2))

def lossFactor (p : Data) := (2:ℝ)^(deltaH p/2)/(deltaH p/2)

theorem logLoss_save (hh : 1/2 < p.h) (hm : 0 < m) :
    logLoss p m ≤ lossFactor p*(m:ℝ)^(-(deltaH p/2)) := by
  have hd := half_pos (deltaH_pos p hh)
  have h₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ : 0 < 2*(m:ℝ) := by positivity
  have ha : Real.log (2*(m:ℝ)) ≤ (2*(m:ℝ))^(deltaH p/2)/(deltaH p/2) := by
    rw [le_div_iff₀ hd,mul_comm,← Real.log_rpow h₁]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  refine (mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg h₀.le (-deltaH p))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₀.le]
  unfold lossFactor
  rw [show -(deltaH p/2) = -deltaH p + deltaH p/2 by ring,Real.rpow_add h₀]
  ring

theorem blockPower_neg (hh : 1/2 < p.h) (hi : i ≤ p.h) (s : ℕ) : blockPower p i s ≤ 0 :=
  max_le (by linarith) (mul_nonpos_of_nonpos_of_nonneg (by simp)
    (half_pos (deltaH_pos p hh)).le)

theorem blockPower_succ (hh : 1/2 < p.h) (i : ℝ) (s : ℕ) :
    -(deltaH p/2)+blockPower p i s ≤ blockPower p i (s+1) := by
  rw [blockPower,blockPower,add_max]
  apply max_le
  · exact (add_le_of_nonpos_left (neg_nonpos.mpr (half_pos (deltaH_pos p hh)).le)).trans
      (le_max_left _ _)
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  push_cast
  ring

def inputPrice (p : Data) (l : ℕ) (b C e E₀ : ℝ) :=
  1+2*p.r+2*(E₀*lossFactor p+discardBound p l b C e E₀)
namespace InputPair
variable (q : InputPair p l n K b C e E₀ c i S w v₀ v₁)
include q


theorem price : 1+2*p.r ≤ inputPrice p l b C e E₀ := by
  have := q.bound_pos
  have := q.cost
  have := half_pos (deltaH_pos p q.domain.order)
  unfold inputPrice lossFactor
  exact le_add_of_nonneg_right (by positivity)

theorem price_one : 1 ≤ inputPrice p l b C e E₀ :=
  (le_add_of_nonneg_right (by linarith [q.radius] : 0 ≤ 2*p.r)).trans q.price

end InputPair

end FoldManifolds

