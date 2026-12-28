module
public import Solution.SlowTail.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two extra powers on the lower slow coordinates of a supported block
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

def tailPrice (p : Data) (l : ℕ) (b C e E₀ : ℝ) :=
  4*forceLip p l b C*E₀*blockCoeff p/(e*μ p 1)

theorem CutDomain.tailPrice_nn (h : CutDomain p l K b C) (he : 0 ≤ e) (hE : 0 ≤ E₀) :
    0 ≤ tailPrice p l b C e E₀ := by
  have := h.lip_nonneg
  have := blockCoeff_pos p
  have := μ_nonneg p 1
  unfold tailPrice
  positivity

namespace IncrementData
variable (h : IncrementData p n e E₀ c y₀ Z G₀)
include h


theorem projected (g : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hi : i ∈ Icc (-p.h) p.h) (hm : J p e ≤ m) (hr : m ≤ r)
    (hk : 0 < k₀) (hkm : 2*k₀ ≤ m) :
    ‖P k₀ (lower p i (partialPath Z G₀ r 0 - partialPath Z G₀ m 0).snd)‖ ≤
      tailPrice p l b C e E₀ * (m:ℝ)^(i-p.h-2)*‖y₀‖ := by
  have h₀ := (past_bounds p g.order e).2.le
  have h₁ : 0 ≤ last p e := (observation_mem g.order g.entry he.1 h.room).2
  have hp := (((h.extended r).evolution.difference (h.extended m).evolution).observed
    hi.2).slow_heat.restrict h₀ h₁ le_rfl
  have hM := (J_pos p e).trans_le hm
  have hD := mul_pos he.1 (μ_pos p g.length hM)
  have hd (j : ℕ) (hj : keeps k₀ j) : slowRate p e m/2 ≤ slowRate p e m-e*μ p j := by
    have hh := slowGap_supported p he.1.le
      (show 2*j ≤ m by simp only [keeps,pde,hk.ne',false_or] at hj; omega)
    unfold slowGap slowRate at hh
    unfold slowRate
    linarith only [hh]
  let B := forceLip p l b C*(E₀*blockCoeff p*(m:ℝ)^(i-p.h)*‖y₀‖)
  refine (hp.bound_low (a := slowRate p e m) (K := B) (half_pos hD) hd ?_ ?_).trans ?_
  · intro j hj
    have hz := h.terminal he.1.le hm hr
      (sub_pos.mp ((half_pos hD).trans_le (hd j hj)))
    change lower p i (partialPath Z G₀ r (last p e) - partialPath Z G₀ m (last p e)).snd j = 0
    rw [lower_coord _ hi.2,hz,mul_zero]
  · intro t ht
    have ht' := Icc_subset_Icc_left h₀ ht
    have hx := g.lipschitz he ht' hi n (partialPath Z G₀ r t) (partialPath Z G₀ m t)
    refine (mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ _).trans hx) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.block g.order he.1 g.length hi hm hr ht' ht.1) g.lip_nonneg
  · have hB : 0 ≤ B := by
      have := g.lip_nonneg
      have := blockCoeff_pos p
      have := h.cost
      unfold B; positivity
    refine (div_le_div_of_nonneg_right (show B ≤ 2*B by linarith only [hB]) (half_pos hD).le).trans_eq ?_
    have hm' := Nat.cast_pos (α := ℝ) |>.mpr hM
    rw [μ_eq_mul_sq p m,Real.rpow_sub hm',Real.rpow_two]
    unfold B tailPrice
    ring_nf

end IncrementData

end FoldManifolds
