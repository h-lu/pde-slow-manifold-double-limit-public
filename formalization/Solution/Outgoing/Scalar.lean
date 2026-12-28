module
public import Solution.Passage.Bounded
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global solutions of a bounded autonomous scalar equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {f : ℝ → ℝ} {L K : NNReal} {x y : ℝ}

theorem bounded_scalar_flow (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ L) (x : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = x ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  have ha (r : ℝ) : ∃ u : ℝ → ℝ, u 0 = x ∧ ∀ t ∈ Ioo (-|r|-1) (|r|+1),
      HasDerivAt u (f (u t)) t := by
    let t₀ : Icc (-|r|-1) (|r|+1) := ⟨0,by constructor <;> linarith [abs_nonneg r]⟩
    let R := Real.toNNReal (L*max (|r|+1-0) (0-(-|r|-1)))
    have h : IsPicardLindelof (fun _ => f) t₀ x R 0 L K :=
      ⟨fun _ _ => hf.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ x _ => hb x,
        by rw [NNReal.coe_zero,sub_zero (R:ℝ)]; exact Real.le_coe_toNNReal _⟩
    obtain ⟨u,hu,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u,hu,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu hd using ha
  have he (r s : ℝ) (ht : s ∈ Ioo (-|r|-1) (|r|+1)) : u s s = u r s := by
    let I := Ioo (max (-|r|-1) (-|s|-1)) (min (|r|+1) (|s|+1))
    have hz : (0:ℝ) ∈ I := by
      simp only [I,mem_Ioo,max_lt_iff,lt_min_iff]; constructor <;> constructor <;>
        linarith [abs_nonneg r,abs_nonneg s]
    have hs : s ∈ I := ⟨max_lt ht.1 (by linarith [neg_abs_le s]),
      lt_min ht.2 (by linarith [le_abs_self s])⟩
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
      (fun _ _ => hf.lipschitzOnWith) hz (f := u s) (g := u r)
      (fun t ht => ⟨hd s t ⟨(max_lt_iff.mp ht.1).2,(lt_min_iff.mp ht.2).2⟩,trivial⟩)
      (fun t ht => ⟨hd r t ⟨(max_lt_iff.mp ht.1).1,(lt_min_iff.mp ht.2).1⟩,trivial⟩)
      ((hu s).trans (hu r).symm) hs
  refine ⟨fun t => u t t,hu 0,fun t => ?_⟩
  have ht : t ∈ Ioo (-|t|-1) (|t|+1) := ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  exact (hd t t ht).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using he t s hs)

theorem scalar_nocross (hf : LipschitzWith K f) (hx : f x = 0)
    {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (f (u t)) t) (hi : x < u 0) {t : ℝ} (ht : t ≤ 0) :
    x < u t := by
  by_contra! hle
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc ht (HasDerivAt.continuousOn (fun t _ => hu t))
    (show x ∈ Icc (u t) (u 0) from ⟨hle,hi.le⟩)
  have he : u = fun _ => x := ODE_solution_unique_univ (v := fun _ => f) (s := fun _ => univ)
    (fun _ => hf.lipschitzOnWith) (fun t => ⟨hu t,trivial⟩)
    (fun t => ⟨by simpa [hx] using hasDerivAt_const t x,trivial⟩) hs
  exact hi.ne' (congrFun he 0)


end FoldManifolds

