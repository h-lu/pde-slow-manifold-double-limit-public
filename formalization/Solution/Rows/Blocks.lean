module
public import Solution.Rows.Orthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for sums of the three spectral blocks of a mixed response
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

variable {B U : ℝ} {x : E} {v : ℕ → E} {b : ℕ → ℝ}

structure OffRows (p : Data) (e : ℝ) (j : ℕ) (D B : ℝ) (x : E) : Prop where
  near : ‖selectRows (CloseFast p e j) x.fst‖ ≤ D*rowDecay p j + B
  fast : Packet p e (μ p) j D (selectRows (farFast p e j) x.fst)
  slow : Packet p e (slowRate p e) j D (selectRows (farSlow j) x.snd)

theorem OffRows.scale {c D' B' : ℝ} (h : OffRows p e j D B x) (he : 0 ≤ e)
    (hd : |c| * D ≤ D') (hb : |c| * B ≤ B') : OffRows p e j D' B' (c • x) := by
  constructor
  · rw [WithLp.smul_fst,map_smul,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h.near (abs_nonneg c)).trans ?_
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hd (by unfold rowDecay; positivity)) hb
  · rw [WithLp.smul_fst,map_smul]
    exact h.fast.scale he hd
  · rw [WithLp.smul_snd,map_smul]
    exact h.slow.scale he hd

theorem OffRows.zero (he : 0 ≤ e) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    OffRows p e j D B 0 := by
  constructor
  · rw [WithLp.zero_fst,map_zero,norm_zero]
    unfold rowDecay; positivity
  · rw [WithLp.zero_fst,map_zero]; exact .zero he hD
  · rw [WithLp.zero_snd,map_zero]; exact .zero he hD

theorem row_partition (p : Data) (e : ℝ) (j : ℕ) (x : E) :
    x - selectedSlow j x =
      pt (selectRows (CloseFast p e j) x.fst + selectRows (farFast p e j) x.fst)
        (selectRows (farSlow j) x.snd) := by
  apply pt_ext
  · rw [fast_sub,selectedSlow,pt_fst,sub_zero,pt_fst]
    exact (selectRows_add_compl _ _).symm
  · rw [slow_sub,selectedSlow,pt_snd,← selectRows_single,selectRows_compl_sub]; rfl

theorem sum_pair {f g : ℕ → X} (s : Finset ℕ) :
    (∑ j ∈ s, pt (f j) (g j)) = pt (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  apply pt_ext
  · exact map_sum fastCL (fun j => pt (f j) (g j)) s
  · exact map_sum slowCL (fun j => pt (f j) (g j)) s

theorem sum_square_split (s : Finset ℕ) (f g : ℕ → ℝ) {A B : ℝ}
    (ha : ∑ j ∈ s, f j ^ 2 ≤ A^2) (hb : ∑ j ∈ s, g j ^ 2 ≤ B^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ j ∈ s, (f j + g j)^2 ≤ (2*A+2*B)^2 := by
  calc
    _ ≤ ∑ j ∈ s, (2*(f j)^2+2*(g j)^2) :=
      Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (f j-g j)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      nlinarith [mul_nonneg hA hB]

theorem rowSeries_scaled (hh : 1/2 < p.h) (hm : 0 < m) (n : ℕ) (D : ℝ) :
    ∑ j ∈ Finset.Ico m n, (D*rowDecay p j)^2 ≤
      (D * (seriesConstant p * (m:ℝ)^(-deltaH p)))^2 := by
  simp only [mul_pow D,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (rowSeries_interval hh hm n) (sq_nonneg D)

theorem OffRows.sum_near (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e)
    (hm : 0 < m) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hv : ∀ j ∈ Ico m n, OffRows p e j D (b j) (v j))
    (hb : ∑ j ∈ Finset.Ico m n, b j ^ 2 ≤ U^2) :
    ‖∑ j ∈ Finset.Ico m n, selectRows (CloseFast p e j) (v j).fst‖ ≤
      2*(D * (seriesConstant p * (m:ℝ)^(-deltaH p))) + 2*U := by
  have hs : 0 ≤ seriesConstant p := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [fast_orthogonal hL he]
  exact (Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
    (hv j (Finset.mem_Ico.mp hj)).near 2).trans
      (sum_square_split _ _ _ (rowSeries_scaled hh hm n D) hb (by positivity) hU)


end FoldManifolds
