module
public import Solution.Assembly.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation of mixed columns and the uniform smallness test
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t D A B U P R : ℝ} {j k n m : ℕ} {a d b : ℕ → ℝ}
  {v : ℕ → E} {Y Z : ℕ → Path}

theorem ResponseColumn.sum (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e) (hm : 0 < m)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (hp : 0 ≤ P) (ha : SquareBound m n A a)
    (hx : SquareBound m n R d) (hb : SquareBound m n B b)
    (hc : ∀ j ∈ Ico m n, ResponseColumn p e j D U P (a j) (d j) (b j) (v j)) :
    ‖∑ j ∈ Finset.Ico m n, v j‖ ≤
      3*rowSumCost p*D*logLoss p m*P + 6*D*B + 4*U*(A+R*P) := by
  have hh₁ := (ha.split (hx.scale hp)).scale hu
  have hh₂ := ((SquareBound.decay hh hm n).scale (mul_nonneg hd hp)).split (hb.scale hd)
  have hf := hh₁.split hh₂
  have ht := OffRows.total hh hL he hm (mul_nonneg hd hp) (hb.scale hd).nn hf.nn
    (fun _ hj => (hc _ hj).off) (hb.scale hd).sum
    ((Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [mul_comm P (d j)] using (hc j (Finset.mem_Ico.mp hj)).principal) 2).trans hf.sum)
  have hs : 0 ≤ seriesConstant p := Real.sqrt_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left (log2_lower hm)
    (show 0 ≤ D*P*seriesConstant p*(m:ℝ)^(-deltaH p) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (log2_lower hm)
    (show 0 ≤ D*P*(m:ℝ)^(-deltaH p) by positivity)
  have h₃ : 0 ≤ D*P*(m:ℝ)^(-deltaH p) := by positivity
  unfold rowSumCost logLoss at *
  linarith only [ht,h₁,h₂,h₃]

theorem ResponseColumn.remainder (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 < e)
    (hm : 0 < m) (hd : 0 ≤ D) (hp : 0 ≤ P) (hb : SquareBound m n B b)
    (hc : ∀ j ∈ Ico m n, ResponseColumn p e j D U P (a j) (d j) (b j) (v j)) :
    ‖∑ j ∈ Finset.Ico m n, (v j - selectedSlow j (v j))‖ ≤
      rowSumCost p*(D*P)*logLoss p m+2*(D*B) :=
  OffRows.sum hh hL he hm (mul_nonneg hd hp) (hb.scale hd).nn
    (fun _ hj => (hc _ hj).off) (hb.scale hd).sum

structure AssemblyGate (p : Data) (e D U R : ℝ) : Prop where
  order : 1/2 < p.h
  length : 0 < p.L
  ep : 0 < e
  exp_nn : 0 ≤ D
  uniform : 0 ≤ U
  decay : 3*rowSumCost p*D*logLoss p (J p e) ≤ 1/4
  radius : 4*U*R ≤ 1/4

def PrefixBound (p : Data) (e τ : ℝ) (k : ℕ) (P : ℝ) (Z : Path) : Prop :=
  ∀ t ∈ stepInterval p e, pastWeight p e τ (k-1) t * ‖Z t‖ ≤ P

def restoreWeight (p : Data) (e τ : ℝ) (k j : ℕ) (t : ℝ) :=
  pastWeight p e τ (k-1) t / tilt p e τ j t

theorem restoreWeight_bound (p : Data) (he : 0 ≤ e) (τ t : ℝ) (hj : j < k) :
    |restoreWeight p e τ k j t| ≤ 1 := by
  unfold restoreWeight
  rw [abs_of_pos (div_pos (pastWeight_pos _ _ _ _ _) (tilt_pos _ _ _ _ _))]
  exact pastWeight_factor p he τ t (by omega)

end FoldManifolds
