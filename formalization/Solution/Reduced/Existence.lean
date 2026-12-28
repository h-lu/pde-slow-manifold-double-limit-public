module
public import Solution.Reduced.Delay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage from delayed equations to a genuine continuous mild solution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {x : X} {u t M : ℝ} {V G : ℕ → ℝ → X} {v g : ℝ → X} {F : ℝ × X → X}

theorem heat_limit (h : ∀ i, HeatPath p x M u (V i) (G i))
    (hv : ∀ t ∈ Icc 0 u, Tendsto (fun i => V i t) atTop (𝓝 (v t)))
    (hg : ∀ t ∈ Icc 0 u, Tendsto (fun i => G i t) atTop (𝓝 (g t))) (j : ℕ) :
    Heat (μ p j) 0 u (fun t => v t j) (fun t => g t j) := by
  intro t ht
  let w := fun s : ℝ => Real.exp (-μ p j*(t-s))
  have hw : Continuous w := by unfold w; fun_prop
  have hs : uIoc 0 t ⊆ Icc 0 u := by
    rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hi : Tendsto (fun i => ∫ s in (0:ℝ)..t, w s * G i s j)
      atTop (𝓝 (∫ s in (0:ℝ)..t, w s * g s j)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun i =>
        (hw.continuousOn.mul (((coeffCL j).continuous.comp_continuousOn
          (h i).load).mono hs)).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun i => Eventually.of_forall fun r hr => ?_
      have hr' := hs hr
      rw [uIoc_of_le ht.1] at hr
      have hw' : w r ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (μ_nonneg p j)) (sub_nonneg.mpr hr.2))
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < w r from Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans ((coord_le _ _).trans ((h i).bound _ hr'))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s h₀ =>
        (((coeffCL j).continuous.tendsto _).comp (hg _ (hs h₀))).const_mul _
  have ha := ((coeffCL j).continuous.tendsto _).comp (hv t ht)
  have hb := ((coeffCL j).continuous.tendsto _).comp (hv 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))
  exact tendsto_nhds_unique_of_eventuallyEq ha ((hb.const_mul (w 0)).add hi)
    (Eventually.of_forall fun i => (h i).heat j t ht)

/-- No uniqueness or differentiability of the load is required for existence. -/
theorem BoundedLoad.solve (h : BoundedLoad F M u) (hL : 0 < p.L) (hu : 0 ≤ u) (x : X) :
    ∃ v : ℝ → X, Continuous v ∧ HeatPath p x M u v (fun r => F (r,v r)) := by
  let δ (i : ℕ) : ℝ := 1 / (i+1:ℝ)
  have hδ (i : ℕ) : 0 < δ i := by unfold δ; positivity
  choose V hV using fun i => h.delay p x (hδ i)
  obtain ⟨v,hv,hx,φ,hφ,hh⟩ := compact_heat hL hu hV
  have hl : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨v,hv,hx,hv.continuousOn,(h.cont.comp (continuous_id'.prodMk hv)).continuousOn,
    fun t ht => h.bound _ ht _,fun t ht => h.mean _ ht _,
    heat_limit (fun i => hV (φ i)) (fun t ht => hh t ht (fun _ => t) (fun _ => ht) tendsto_const_nhds)
      (fun t ht => ?_)⟩
  have hm : Tendsto (fun i => lag (δ (φ i)) t) atTop (𝓝 t) := by
    simpa [lag,max_eq_right ht.1] using
      (tendsto_const_nhds (x := (0:ℝ))).max (hl.const_sub t)
  exact (h.cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    (hh t ht _ (fun i => lag_mem (hδ (φ i)).le ht) hm))


end FoldManifolds

