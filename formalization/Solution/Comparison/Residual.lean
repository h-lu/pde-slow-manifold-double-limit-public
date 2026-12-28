module
public import Solution.Comparison.Collective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact rank residual after removal of the shared response columns
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

variable {v : X} {ys ys' : ℕ → Path}

def sharedColumns (p : Data) (n : ℕ) (e τ i : ℝ) (ys ys' : ℕ → Path) (j : ℕ) :=
  sharedStep p n e τ i j (ys j) (ys' j)

def differencePaths (p : Data) (i : ℝ) (Z Z' : Path) (ys ys' : ℕ → Path) (j : ℕ) :=
  rankPath p i (partialPath Z ys j) (partialPath Z' ys' j)

theorem sharedColumns_sum (hi : i ≤ p.h) (ys ys' : ℕ → Path) (n : ℕ) (e τ t : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.Ico (J p e) k,
      restoreWeight p e τ k j t • sharedColumns p n e τ i ys ys' j t) =
      pastWeight p e τ (k-1) t • obs p i
        ((∑ j ∈ Finset.Ico (J p e) k, ys j t) -
          restrictPair n (∑ j ∈ Finset.Ico (J p e) k, ys' j t)) := by
  simp only [sharedColumns,sharedStep,obs_smul hi,restoreWeight_tilt,← Finset.smul_sum]
  simp only [← obsCL_apply hi,map_sub,map_sum,Finset.sum_sub_distrib]

theorem Increments.residual (hy : Increments p n e τ v Z ys) (hy' : Increments p m e τ v Z' ys')
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) (hi : i ∈ Icc (-p.h) p.h)
    (hz' : Extended p m e (past p e) (last p e) Z') (hk : k ∈ Icc (J p e) n)
    (ht : t ∈ stepInterval p e) :
    ‖pastWeight p e τ (k-1) t • differencePaths p i Z Z' ys ys' k t -
      ∑ j ∈ Finset.Ico (J p e) k, restoreWeight p e τ k j t •
        sharedColumns p n e τ i ys ys' j t‖ ≤
        ‖obs p i (Z t-Z' t)‖ + inverseScale p/e*(n:ℝ)^(i-p.h-2)*(2*forceBound p l b C) := by
  have hn := ((J_pos p e).trans_le hk.1).trans_le hk.2
  have hc := hy'.collective h he he' hi hz' hn hk.2 ht
  simp only [hy'.partial hk.1,add_sub_cancel_left] at hc
  rw [sharedColumns_sum hi.2,differencePaths,rankPath,hy.partial hk.1,hy'.partial hk.1,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (pastWeight_pos _ _ _ _ _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pastWeight_le _ _ _ _ _)).trans ?_
  have h₀ (x y s r : E) : obs p i (x+s-(y+r)) - obs p i (s-restrictPair n r) =
      obs p i (x-y) + obs p i (restrictPair n r-r) := by
    simp only [← obsCL_apply hi.2,map_add,map_sub]
    abel
  rw [h₀]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hc)

theorem SquareBound.const_zero (m n : ℕ) : SquareBound m n 0 (fun _ => 0) :=
  ⟨le_rfl,fun _ _ => le_rfl,by simp⟩

theorem Increments.stabilize (h : Increments p m e τ v Z ys) (hv : P k v = v) (hk : 0 < k)
    (hj : k ≤ j) : partialPath Z ys j = partialPath Z ys k := by
  have h₀ (r : ℕ) (hr : k ≤ r) : ys r = 0 := by
    have hi := h r
    split at hi
    · exact hi.2.2 (P_eq_iff.mp hv r (fun a => hr.not_gt (a.resolve_left hk.ne')))
    · exact hi
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [partialPath_succ,h₀ _ hj,add_zero,ih]

end FoldManifolds
