module
public import Solution.SlowTail.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong and observed increments with a common exponential weight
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

structure IncrementData (p : Data) (n : ℕ) (e E₀ c : ℝ) (v : X) (Z : Path) (G : ℕ → Path) : Prop where
  one : OneStep p n e E₀ c
  start : Extended p n e (past p e) (last p e) Z
  inc : Increments p n e 0 v Z G
  room : (0:ℝ) ∈ Icc 0 (horizon p e)
  cost : 0 ≤ E₀

namespace IncrementData
variable (h : IncrementData p n e E₀ c y₀ Z G₀)
include h


theorem extended (r) : Extended p n e (past p e) (last p e) (partialPath Z G₀ r) :=
  h.inc.extended h.start r

theorem load (he : 0 < e) (hL : 0 < p.L) (hi : i ∈ Icc (-p.h) p.h) (hm : J p e ≤ m)
    (hj : m ≤ j) (ht : t ∈ stepInterval p e) (ht₀ : 0 ≤ t) :
    let y := Real.exp (slowRate p e m*t) • obs p i (G₀ j t)
    let U := E₀*(lengthFactor p*(m:ℝ)^(i-p.h))
    ‖y‖ ≤ U*|y₀ j| ∧ ‖y-selectedSlow j y‖ ≤ rowDecay p j * (U*|y₀ j|) := by
  intro y U
  have h₀ := h.cost
  have h₁ := lengthFactor_pos p
  have hu : 0 ≤ U := by unfold U; positivity
  have hk := h.inc j
  have hm' := (J_pos p e).trans_le hm
  have hd := rowDecay_pos p (hm'.trans_le hj)
  split at hk
  next ha =>
    have hz := h.extended j
    obtain ⟨Y,hY,_,hy⟩ := h.one _ h.room j ha.1 ha.2 _ hz.continuous
      (fun _ ht => hz.fluc ht) (y₀ j)
    have hb := (hy _ ht).2 i hi
    rw [hk.2.1 _ hY ht,sub_zero] at hb
    have hw := (Real.rpow_le_rpow_of_nonpos (q_pos p m) (q_mono p hj)
      (show (i-p.h)/2 ≤ 0 by linarith [hi.2])).trans (weight_to_power hL hi hm')
    have hr := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (slowRate_mono p he.le hj) ht₀)
    have hr' := mul_le_mul_of_nonneg_right hw (abs_nonneg (y₀ j))
    have hx := hb.1
    have hx' := hb.2
    change ‖obs p i (_ - selectedSlow j _)‖ ≤ _ at hx'
    rw [obs_smul hi.2,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    rw [obs_sub _ hi.2,obs_selected_comm hi.2,obs_smul hi.2,selectedSlow_smul,← smul_sub,
      norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hx'
    unfold y U
    rw [selectedSlow_smul,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    constructor
    · exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
        (hx.trans ((mul_le_mul_of_nonneg_left hr' h₀).trans_eq (by ring)))
    · exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
        (hx'.trans ((mul_le_mul_of_nonneg_left hr' (mul_nonneg h₀ hd.le)).trans_eq (by ring)))
  · have hz : y = 0 := by unfold y; rw [hk,Pi.zero_apply,obs_zero hi.2,smul_zero]
    have hh : selectedSlow j 0 = 0 := by
      rw [selectedSlow,WithLp.zero_snd,lp.coeFn_zero,Pi.zero_apply,zero_smul]; rfl
    rw [hz,hh,sub_zero,norm_zero]
    exact ⟨by positivity,by positivity⟩

end IncrementData

end FoldManifolds

