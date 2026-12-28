module
public import Solution.Dynamics.Semigroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of the scalar heat equations and the retained fluctuation space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l t u k : ℝ} {F : Path} {y : E}

theorem duhamel_row (p : Data) (e l u : ℝ) (y : E) (hf : Continuous F)
    (A : E →L[ℝ] ℝ) (hA : ∀ τ ≥ 0, ∀ x, A (heatPair p e τ x) = Real.exp (-k*τ)*A x) :
    Heat k l u (A ∘ duhamel p e l y F) (A ∘ F) := by
  intro t ht
  rw [Function.comp_apply,Function.comp_apply,duhamel_initial,duhamel,map_add,
    hA _ (sub_nonneg.mpr ht.1),← A.intervalIntegral_comp_comm (heatPair_integrable p e t l t hf)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun r hr => hA _ (sub_nonneg.mpr hr.2) _

theorem duhamel_fast (p : Data) (e l u : ℝ) (y : E) (hf : Continuous F) (j : ℕ) :
    Heat (μ p j) l u (fun r => (duhamel p e l y F r).fst j) (fun r => (F r).fst j) :=
  duhamel_row p e l u y hf (fastRow j) fun _ h x => heatPair_fst p e h x j

theorem duhamel_slow (p : Data) (he : 0 ≤ e) (l u : ℝ) (y : E) (hf : Continuous F) (j : ℕ) :
    Heat (e*μ p j) l u (fun r => (duhamel p e l y F r).snd j) (fun r => (F r).snd j) :=
  duhamel_row p e l u y hf (slowRow j) fun _ h x => heatPair_snd p he h x j

theorem Heat.zero_of_data {x f : ℝ → ℝ} (h : Heat k l u x f)
    (hx : x l = 0) (hf : ∀ r ∈ Icc l u, f r = 0) (ht : t ∈ Icc l u) : x t = 0 := by
  rw [h _ ht,hx,mul_zero,zero_add]
  have hi : EqOn (fun r => Real.exp (-k*(t-r))*f r) (fun _ => 0) (uIcc l t) := by
    rw [uIcc_of_le ht.1]
    exact fun r hr => by dsimp; rw [hf r (Icc_subset_Icc_right ht.2 hr),mul_zero]
  rw [intervalIntegral.integral_congr hi,intervalIntegral.integral_zero]

theorem P_eq_iff {x : X} : P n x = x ↔ ∀ j, ¬keeps n j → x j = 0 := by
  constructor
  · intro h j hj
    exact (congrArg (fun z : X => z j) h).symm.trans (by rw [P_apply,ite_eq_right hj])
  · intro h
    exact eq_of_coords fun j => by
      rw [P_apply]
      split
      · rfl
      · next hj => exact (h j hj).symm

theorem duhamel_fluc (p : Data) (he : 0 ≤ e) (hy : fluc n y) (hf : Continuous F)
    (hr : ∀ r ∈ Icc l u, fluc n (F r)) (ht : t ∈ Icc l u) :
    fluc n (duhamel p e l y F t) := by
  refine ⟨⟨P_eq_iff.mpr (fun j hj => (duhamel_fast p e l u y hf j).zero_of_data
    (by rw [duhamel_initial]; exact P_eq_iff.mp hy.1.1 _ hj)
    (fun _ hs => P_eq_iff.mp (hr _ hs).1.1 _ hj) ht),
    P_eq_iff.mpr (fun j hj => (duhamel_slow p he l u y hf j).zero_of_data
      (by rw [duhamel_initial]; exact P_eq_iff.mp hy.1.2 _ hj)
      (fun _ hs => P_eq_iff.mp (hr _ hs).1.2 _ hj) ht)⟩,?_⟩
  exact (duhamel_slow p he l u y hf 0).zero_of_data (by rw [duhamel_initial]; exact hy.2)
    (fun _ hs => (hr _ hs).2) ht

theorem duhamel_evolution (p : Data) (he : 0 ≤ e) (hu : l ≤ u)
    (hy : fluc n y) (hf : Continuous F) (hr : ∀ r ∈ Icc l u, fluc n (F r)) :
    Evolution p n e l u (duhamel p e l y F) F :=
  ⟨hu,(duhamel_continuous _ _ _ _ hf).continuousOn,hf.continuousOn,
    fun _ ht => (duhamel_fluc p he hy hf hr ht).1,
    fun j => ⟨duhamel_fast _ _ _ _ _ hf j,duhamel_slow _ he _ _ _ hf j⟩⟩


end FoldManifolds
