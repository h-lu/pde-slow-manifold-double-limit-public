module
public import Solution.Attraction.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gain of one spatial order in the nonlinearities on positive-age strips
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

def firstWeights (p : Data) := weights {p with h := 1}

theorem firstWeights_apply (hL : 0 < p.L) (j : ℕ) :
    firstWeights p j = (q p j)^(-(1:ℝ)/2) :=
  weights_apply {p with h := 1} (by change (1:ℝ)/2 < 1; norm_num) hL j

theorem firstWeights_pos (hL : 0 < p.L) (j : ℕ) : 0 < firstWeights p j :=
  (firstWeights_apply hL j).symm ▸ Real.rpow_pos_of_pos (q_pos p j) _

theorem firstWeights_le (hL : 0 < p.L) (j : ℕ) : firstWeights p j ≤ 1 := by
  rw [firstWeights_apply hL]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_q _ _) (by norm_num)

def RowSmooth (p : Data) (D₀ : ℝ) (x : X) : Prop := ∀ j, q p j*|x j| ≤ D₀

theorem RowSmooth.energy (hL : 0 < p.L) (hx : RowSmooth p D₀ x) (S : Finset ℕ) :
    energySum p (p.h+1) S (coeff p x) ≤ (D₀*‖firstWeights p‖)^2 := by
  have hD : 0 ≤ D₀ := (mul_nonneg (q_pos p 0).le (abs_nonneg _)).trans (hx 0)
  rw [← weighted_norm]
  refine pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_coords_mul hD ?_) 2
  intro j
  rw [abs_of_pos (firstWeights_pos hL j)]
  by_cases hj : j ∈ S
  · rw [weighted_abs _ _ _ hj,coeff,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),
      ← mul_assoc,← Real.rpow_add (q_pos _ _),show (p.h+1)/2 + -p.h/2 = -1/2+1 by ring,
      Real.rpow_add_one (q_pos p j).ne',mul_assoc,firstWeights_apply hL,mul_comm D₀]
    exact mul_le_mul_of_nonneg_left (hx _) (Real.rpow_pos_of_pos (q_pos _ _) _).le
  rw [weighted_apply,ite_eq_right hj,abs_zero]
  exact mul_nonneg hD (firstWeights_pos hL j).le

def smoothCost (p : Data) (C D₀ : ℝ) (l : ℕ) :=
  Real.sqrt (compCost p C (2*(D₀*‖firstWeights p‖)^2) l (p.h+1))

theorem FieldBox.smooth_mode (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hw : FieldBox K b e w) (hf : ScalarBudget l b C F) (hl : p.h+1 ≤ l)
    (hx : RowSmooth p D₀ w.fst) (hy : RowSmooth p D₀ w.snd) (j : ℕ) :
    |mode p F e w j| ≤ smoothCost p C D₀ l * firstWeights p j := by
  let f := fun n => evalPoly p (Finset.range n) F e (coeff p w.fst) (coeff p w.snd)
  have ht (j : ℕ) : Tendsto (fun n => scalarMode p (f n) j) atTop
      (𝓝 (scalarMode p (atField p F e w) j)) := by
    refine scalarMode_limit hL (fun n => evalPoly_continuous hf (hw.polys ha _))
      (fun n s hs => hf.value ((hw.polys ha _).mem hs)) ?_ j
    intro s _
    exact (hf.2 _ (hw.mem ha s)).1.continuousAt.tendsto.comp
      ((hasSum_field p hh hL w.fst s).tendsto_sum_nat.prodMk_nhds
        ((hasSum_field p hh hL w.snd s).tendsto_sum_nat.prodMk_nhds tendsto_const_nhds))
  have hm (S : Finset ℕ) : sumEnergy p (p.h+1) S (coeff p w.fst) (coeff p w.snd) ≤
      2*(D₀*‖firstWeights p‖)^2 := by
    rw [sumEnergy_eq,two_mul]
    exact add_le_add (hx.energy hL _) (hy.energy hL _)
  obtain ⟨hmem,hbound⟩ := pack_energy p (c := scalarMode p (atField p F e w)) (s := p.h+1)
    (fun S => le_of_tendsto (energySum_limit p ht _ _) (Eventually.of_forall fun n =>
      evalPoly_cost hL hf (hw.polys ha _) ⟨by linarith,hl⟩ (hm _) S))
  have hi := mul_le_mul_of_nonneg_right
    ((coord_le _ j).trans (Real.le_sqrt_of_sq_le hbound)) (firstWeights_pos hL j).le
  dsimp only at hi
  rw [pack_apply hmem,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),
    firstWeights_apply hL,mul_right_comm,← Real.rpow_add (q_pos _ _),
    show (p.h+1)/2 + -1/2 = p.h/2 by ring] at hi
  rw [mode,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),firstWeights_apply hL]
  exact hi

end FoldManifolds
