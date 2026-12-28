module
public import Solution.Relative.Barrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Placing a single barrier within a bounded distance of the last starting row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s H L h : ℝ} {Y F : Path} {y z : E}

def barrierWidth (p : Data) (L : ℝ) := 1 + rootFluxLip p^2 + L
def barrierRate (p : Data) (L : ℝ) := 3*barrierWidth p L + 1 + L^2

structure StartingCut (p : Data) (e L H : ℝ) : Prop where
  barrier : RateBarrier p e H L
  initial : seedLevel p e ≤ H
  excess : H+1+L^2 ≤ slowRate p e (J p e-1) + barrierRate p L

theorem exists_rate_barrier (hL : 0 < p.L) (he : e ∈ Ioc 0 (1/16))
    (hj : 0 < j) (hl : 0 ≤ L) (hh : L ≤ h) (hh' : 4*h ≤ bandWidth p e j) :
    ∃ a ∈ Icc h (3*h), RateBarrier p e (slowRate p e j+a) L := by
  have hp : 0 ≤ h := hl.trans hh
  have close {k : ℕ} {a : ℝ} (ha : a ∈ Icc h (3*h))
      (hk : |μ p k-(slowRate p e j+a)| < L) : CloseFast p e j k := by
    unfold CloseFast fastGap
    apply abs_lt.mpr
    constructor <;> linarith only [(abs_lt.mp hk).1,(abs_lt.mp hk).2,ha.1,ha.2,hh,hh',hp]
  have hs (a : ℝ) (ha : a ∈ Icc h (3*h)) (k : ℕ) :
      L ≤ |e*μ p k-(slowRate p e j+a)| := by
    by_cases hk : k = j
    · subst k
      rw [slowRate,sub_add_cancel_left]
      exact (hh.trans ha.1).trans (by rw [abs_neg]; exact le_abs_self _)
    have hd := slowGap_separated hL he.1 hk
    change bandWidth p e j ≤ |e*μ p k-slowRate p e j| at hd
    by_contra! h'
    exact (not_lt.mpr hd) (abs_lt.mpr
      ⟨by linarith [(abs_lt.mp h').1,ha.1],by linarith [(abs_lt.mp h').2,ha.2]⟩)
  by_cases ha : ∀ k, L ≤ |μ p k-(slowRate p e j+h)|
  · exact ⟨h,⟨le_rfl,by linarith⟩,fun k => ⟨ha k,hs h ⟨le_rfl,by linarith⟩ k⟩⟩
  push Not at ha
  obtain ⟨k,hk⟩ := ha
  have h₁ : h ∈ Icc h (3*h) := ⟨le_rfl,by linarith⟩
  have h₂ : 3*h ∈ Icc h (3*h) := ⟨by linarith,le_rfl⟩
  refine ⟨3*h,h₂,fun m => ⟨?_,hs (3*h) h₂ m⟩⟩
  by_contra! hm
  have heq := (close h₁ hk).unique hL he hj (close h₂ hm)
  subst m
  linarith [(abs_lt.mp hk).2,(abs_lt.mp hm).1]

theorem starting_cut (hL : 0 < p.L) (hB : 1 ≤ p.B) (hl : 0 ≤ L) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ H, StartingCut p e L H := by
  let h := barrierWidth p L
  have hp := μ_pos p hL (by decide : 0 < 1)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16),
    absorb_inverse_power (1+16*h/μ p 1) 1 hB,
    (J_tendsto p (zero_lt_one.trans_le hB)).eventually (eventually_ge_atTop 2)]
    with e he hJ hj
  have he' := he.1
  have hx := hJ.trans (J_lower p e)
  rw [Real.rpow_neg_one] at hx
  have hs : 4*h ≤ bandWidth p e (J p e-1) := by
    rw [bandWidth,Nat.cast_sub (show 1 ≤ J p e by omega),Nat.cast_one]
    field_simp at hx
    linarith only [hx,mul_le_mul_of_nonneg_left (he.2.trans (by norm_num : (1:ℝ)/16 ≤ 1)) hp.le]
  obtain ⟨a,ha,hb⟩ := exists_rate_barrier hL he (by omega : 0 < J p e-1) hl
    (by unfold h barrierWidth; linarith [sq_nonneg (rootFluxLip p)] : L ≤ h) hs
  refine ⟨_,hb,?_,?_⟩
  · unfold seedLevel slowRate
    unfold h barrierWidth at ha
    linarith [ha.1]
  · change _ ≤ _ + (3*h+1+L^2)
    linarith [ha.2]

end FoldManifolds

