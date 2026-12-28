module
public import Solution.JetSum.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the large early-time derivative by the past exponential weight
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

def allTimeCost (p : Data) (l : ℕ) (b C e : ℝ) :=
  1+(J p e:ℝ)^2 + pastCost p l b C e (past p e/2)

def lateTimeCost (p : Data) (l : ℕ) (b C e : ℝ) :=
  1+(8+2*forceBound p l b C)/(e*μ p 1)

structure ClockBudget (p : Data) (l : ℕ) (b C e τ L : ℝ) : Prop where
  one : 1 ≤ L
  initial : pastCost p l b C e τ ≤ L
  velocity : ∀ t ∈ stepInterval p e, pastWeight p e τ (J p e-1) t *
    (if 1/2 ≤ t then 1 else 1+(J p e:ℝ)^2) ≤ L

theorem pastCost_anti (h : CutDomain p l K b C) (he : 0 < e)
    (hs : past p e < s) (ht : s ≤ τ) :
    pastCost p l b C e τ ≤ pastCost p l b C e s := by
  have := h.entry
  have := μ_pos p h.length (by decide : 0 < 1)
  have := sub_pos.mpr hs
  unfold pastCost
  exact div_le_div_of_nonneg_left (by unfold forceBound compositionBound; positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (by positivity))

theorem allTime_budget (h : CutDomain p l K b C) (he : 0 < e)
    (hτ : past p e/2 ≤ τ) : ClockBudget p l b C e τ (allTimeCost p l b C e) := by
  have hl : past p e < past p e/2 := by linarith [(past_bounds p h.order e).2]
  have hh := pastCost_nonneg h he hl
  have h₁ : 1+(J p e:ℝ)^2 ≤ allTimeCost p l b C e := le_add_of_nonneg_right hh
  have h₂ := (le_add_of_nonneg_right (sq_nonneg _)).trans h₁
  refine ⟨h₂,(pastCost_anti h he hl hτ).trans (le_add_of_nonneg_left (by positivity)),?_⟩
  intro t _
  split
  · rw [mul_one]; exact (pastWeight_le _ _ _ _ _).trans h₂
  exact (mul_le_of_le_one_left (by positivity) (pastWeight_le _ _ _ _ _)).trans h₁

theorem early_damping (hL : 0 < p.L) (he : 0 < e) (hj : 2 ≤ j)
    (hτ : 1 ≤ τ) (ht : t < 1/2) :
    pastWeight p e τ (j-1) t * (j:ℝ)^2 ≤ 8/(e*μ p 1) := by
  have hμ := μ_pos p hL (by decide : 0 < 1)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hm : (j:ℝ)/2 ≤ ((j-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]
  have hh : e * μ p 1 * (j:ℝ)^2 / 8 ≤ slowRate p e (j-1) * (τ-t) := by
    rw [slowRate,μ_eq_mul_sq p (j-1)]
    have h₀ := pow_le_pow_left₀ (by positivity) hm 2
    have h₁ := mul_le_mul h₀ (show (1:ℝ)/2 ≤ τ-t by linarith) (by norm_num) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos he hμ).le]
  rw [pastWeight_past p he.le _ (by linarith),tilt,
    show slowRate p e (j-1)*(t-τ) = -(slowRate p e (j-1)*(τ-t)) by ring,Real.exp_neg]
  refine le_trans (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity : 0 < e*μ p 1*(j:ℝ)^2/8)
      (hh.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))))
    (sq_nonneg _)) ?_
  apply le_of_eq
  field_simp

theorem lateTime_budget (h : CutDomain p l K b C) (he : 0 < e) (hj : 2 ≤ J p e)
    (hτ : 1 ≤ τ) : ClockBudget p l b C e τ (lateTimeCost p l b C e) := by
  have hμ := μ_pos p h.length (by decide : 0 < 1)
  have h₀ : 0 ≤ 2*forceBound p l b C := by
    have := h.entry; unfold forceBound compositionBound; positivity
  have hh : 1+8/(e*μ p 1) ≤ lateTimeCost p l b C e := by
    rw [lateTimeCost,add_div]; linarith [div_nonneg h₀ (mul_pos he hμ).le]
  have h₁ : 1 ≤ lateTimeCost p l b C e := (le_add_of_nonneg_right (by positivity)).trans hh
  refine ⟨h₁,?_,?_⟩
  · have ha := (past_bounds p h.order e).2
    have hb : 1 ≤ τ-past p e := by linarith
    refine (div_le_div_of_nonneg_left h₀ (mul_pos he hμ)
      (le_mul_of_one_le_right (mul_pos he hμ).le hb)).trans ?_
    rw [lateTimeCost,add_div]; linarith [show 0 ≤ 8/(e*μ p 1) by positivity]
  intro t _
  split
  · rw [mul_one]; exact (pastWeight_le _ _ _ _ _).trans h₁
  next ht =>
    rw [mul_add,mul_one]
    exact (add_le_add (pastWeight_le _ _ _ _ _) (early_damping h.length he hj hτ
      (lt_of_not_ge ht))).trans hh


def directionNorm (p : Data) (i L : ℝ) (u : D) := L*|u.fst| + ‖lower p i (ext u.snd)‖

theorem directionNorm_le (hi : i ≤ p.h) (hL : 0 ≤ L) (u : D) :
    directionNorm p i L u ≤ (L+1)*‖u‖ := by
  have ht : |u.fst| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact WithLp.norm_fst_le _ _
  rw [directionNorm,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht hL)
    ((norm_lower_le _ hi _).trans ((norm_ext u.snd).le.trans (WithLp.norm_snd_le _ _)))

theorem StarterBounds.jet_size (hs : StarterBounds p S n e E₀) (hE : 0 ≤ E₀)
    (q : PrefixJets p n e (S.m e n) F) (hx : x ∈ wideSet p e)
    (hi : i ∈ Icc (-p.h) p.h) (hc : ClockBudget p l b C e x.fst L) (u : D) :
    JetSize p l n b C e i E₀ (directionNorm p i L u) (S.m e n) F x u := by
  have hL := zero_le_one.trans hc.one
  have ht : L*|u.fst| ≤ directionNorm p i L u := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨(le_mul_of_one_le_left (abs_nonneg _) hc.one).trans ht,
    (mul_le_mul_of_nonneg_right hc.initial (abs_nonneg _)).trans ht,
    le_add_of_nonneg_left (by positivity),?_⟩
  intro t hmem
  refine (mul_le_mul_of_nonneg_left (hs.jet hE q hx hmem hi u) (pastWeight_pos _ _ _ _ _).le).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (hc.velocity t hmem)
    (mul_nonneg (abs_nonneg u.fst) hE)
  have h₂ := mul_le_of_le_one_left (mul_nonneg hE (norm_nonneg (lower p i (ext u.snd))))
    (pastWeight_le p e x.fst (J p e-1) t)
  unfold directionNorm
  linarith only [h₁,h₂]


end FoldManifolds
