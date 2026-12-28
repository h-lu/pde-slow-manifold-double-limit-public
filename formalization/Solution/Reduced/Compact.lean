module
public import Solution.Reduced.Dominated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness for moving times of bounded heat paths
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {x : X} {u t M : ℝ} {V G : ℕ → ℝ → X}

theorem compact_heat (hL : 0 < p.L) (hu : 0 ≤ u) (h : ∀ i, HeatPath p x M u (V i) (G i)) :
    ∃ v : ℝ → X, Continuous v ∧ v 0 = x ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t ∈ Icc 0 u, ∀ s : ℕ → ℝ, (∀ i, s i ∈ Icc 0 u) → Tendsto s atTop (𝓝 t) →
        Tendsto (fun i => V (φ i) (s i)) atTop (𝓝 (v t)) := by
  obtain ⟨R,φ,hφ,ht⟩ := heat_subseq hL h
  let a := projIcc 0 u hu
  let y := fun t j => R j (a t)
  let B := heatEnvelope p x M
  have ha : Continuous a := continuous_projIcc
  have hr (j) (r : Icc 0 u) :
      Tendsto (fun i => V (φ i) r.val j) atTop (𝓝 (R j r)) :=
    (continuous_eval_const r).continuousAt.tendsto.comp (ht j)
  have hy (t j) : |y t j| ≤ B j :=
    le_of_tendsto (hr j (a t)).abs (Eventually.of_forall fun i =>
      (h (φ i)).envelope hL (a t).property j)
  let v := fun t => pack (y t)
  have hv (t j) : v t j = y t j := pack_apply ((lp.memℓp B).mono'
    (fun i => by rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact (hy t i).trans (le_abs_self _))) j
  have hv' (t j) : |v t j| ≤ B j := by rw [hv]; exact hy _ _
  refine ⟨v,continuous_iff_continuousAt.mpr (fun t => ?_),?_,φ,hφ,fun t h₀ s hs hst => ?_⟩
  · apply tendsto_dominated_rows (Eventually.of_forall hv') (hv' t)
    intro j
    simp only [hv]
    exact ((R j).continuous.comp ha).continuousAt
  · apply eq_of_coords
    intro j
    have h₀ : (0:ℝ) ∈ Icc 0 u := left_mem_Icc.mpr hu
    have hi := hr j ⟨0,h₀⟩
    simp only [HeatPath.start (h _)] at hi
    rw [hv,show y 0 j = R j ⟨0,h₀⟩ by simp [y,a]]
    exact tendsto_nhds_unique hi tendsto_const_nhds
  · refine tendsto_dominated_rows (Eventually.of_forall fun i => (h (φ i)).envelope hL (hs i))
      (hv' t) (fun j => ?_)
    have hs' : Tendsto (fun i => a (s i)) atTop (𝓝 (a t)) := (ha.tendsto t).comp hst
    have hi := continuous_eval.continuousAt.tendsto.comp ((ht j).prodMk_nhds hs')
    rw [hv]
    refine hi.congr (fun i => ?_)
    change (h (φ i)).row j (a (s i)) = _
    rw [show a (s i) = ⟨s i,hs i⟩ from projIcc_of_mem hu (hs i)]
    rfl


end FoldManifolds
