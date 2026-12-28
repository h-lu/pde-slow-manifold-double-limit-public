module
public import Solution.Continuation.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar test including rows outside its prescribed band
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}

theorem rowFactor_of_small (hc : ContinuousOn f (Icc a u)) (hH : 1 ≤ H)
    (hb : ∀ t ∈ Icc a u, |f t| ≤ |s|) : RowFactor a u s H f := by
  refine ⟨hc,fun t ht r hr hd => ?_⟩
  apply le_trans _ hH
  rw [Real.exp_le_one_iff]
  unfold Directed at hd
  split at hd
  next h =>
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hd fun x hx => neg_nonneg.mpr (sub_nonpos.mpr
      ((le_abs_self _).trans ((hb x (Icc_subset_Icc ht.1 hr.2 hx)).trans_eq (abs_of_nonneg h))))
  next h =>
    rw [intervalIntegral.integral_symm,neg_nonpos]
    apply intervalIntegral.integral_nonneg hd
    intro x hx
    have hh := hb x (Icc_subset_Icc hr.1 ht.2 hx)
    rw [abs_of_neg (not_le.mp h)] at hh
    exact sub_nonneg.mpr (by linarith [neg_le_abs (f x)])

def DiagonalTest (p : Data) (n : ℕ) (e : ℝ) (j : ℕ) (H : ℝ) : Prop :=
  ∀ k, CloseFast p e j k → ∀ Y : Path, ContinuousOn Y (stepInterval p e) →
    (∀ t ∈ stepInterval p e, fluc n (Y t)) →
      RowFactor (past p e) (last p e) (fastGap p e j k) H
        (fun t => fastDiagonal p n e k t (Y t))

theorem CloseFast.kept (hL : 0 < p.L) (he : e ∈ Ioc 0 (1/16)) (hj : 0 < j)
    (hn : keeps n j) (hk : CloseFast p e j k) : keeps n k := by
  rcases hn with h|h
  · exact Or.inl h
  · have := hk.remote hL he hj
    exact Or.inr (by omega)

theorem RowTest.all_rows (hr : RowTest p n e H ζ) (hH : 1 ≤ H)
    (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1/16)
    (hj : J p e ≤ j) (hn : keeps n j) (hl : forceLip p l b C ≤ ζ*e*j) :
    DiagonalTest p n e j H := by
  intro k hk Y hc hy
  by_cases hg : |fastGap p e j k| < ζ*e*j
  · exact hr j hj hn k (hk.kept h.length ⟨he.1,he'⟩ ((J_pos p e).trans_le hj) hn) hg Y hc hy
  apply rowFactor_of_small (h.fastDiagonal_path he hc n k) hH
  intro t ht
  refine le_trans ?_ (hl.trans (le_of_not_gt hg))
  have hb := h.lipschitz_field he ht n (Y t) (fastUnit k)
  rw [fastUnit_norm,mul_one] at hb
  exact (coord_le _ _).trans ((WithLp.norm_fst_le _ _).trans hb)

end FoldManifolds
