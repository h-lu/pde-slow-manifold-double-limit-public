module
public import Solution.Outgoing.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The backward end of a quadratic escape orbit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {f u : ℝ → ℝ} {c C x y : ℝ}

theorem quadratic_backward (hc : 0 < c) (hy : u 0 = y)
    (hd : ∀ t ≤ 0, HasDerivAt u (f (u t)) t)
    (hx : ∀ t ≤ 0, x < u t) (hm : Monotone u)
    (hl : ∀ a ∈ Icc x y, c*(a-x)^2 ≤ f a) : Tendsto u atBot (𝓝 x) := by
  rw [tendsto_order]
  refine ⟨fun a ha => (eventually_le_atBot 0).mono fun t ht => ha.trans (hx t ht),fun a ha => ?_⟩
  let b := c*(a-x)^2
  have hb : 0 < b := mul_pos hc (sq_pos_of_pos (sub_pos.mpr ha))
  filter_upwards [eventually_le_atBot 0,eventually_lt_atBot (-((y-x)/b))] with t ht he
  by_contra! hn
  have hh : ∀ s ∈ interior (Icc t 0), b ≤ deriv u s := by
    intro s hs
    obtain ⟨hs₁,hs₂⟩ := (show s ∈ Icc t 0 from interior_subset hs)
    rw [(hd s hs₂).deriv]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_right (hn.trans (hm hs₁)) x) 2)
      hc.le) (hl _ ⟨(hx _ hs₂).le,(hm hs₂).trans_eq hy⟩)
  have hi := (convex_Icc t (0:ℝ)).mul_sub_le_image_sub_of_le_deriv (f := u)
    (fun s hs => (hd s hs.2).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (show s ∈ Icc t 0 from interior_subset hs).2).differentiableAt.differentiableWithinAt)
    hh t (left_mem_Icc.mpr ht) 0 (right_mem_Icc.mpr ht) ht
  have hf := (div_lt_iff₀ hb).mp (show (y-x)/b < -t by linarith)
  linarith [hx _ ht]

theorem quadratic_escape (hxy : x < y) (hc : 0 < c)
    {K : NNReal} (hl : LipschitzOnWith K f (Icc x y))
    (hf : ∀ a ∈ Icc x y, f a ∈ Icc (c*(a-x)^2) (C*(a-x)^2)) :
    ∃ u : ℝ → ℝ, u 0 = y ∧ Tendsto u atBot (𝓝 x) ∧
      ∀ t ≤ 0, u t ∈ Ioc x y ∧ HasDerivAt u (f (u t)) t := by
  let m := fun a => min (max a x) y
  have hm : LipschitzWith 1 m := (LipschitzWith.id.max_const _).min_const _
  have hr (a) : m a ∈ Icc x y :=
    ⟨le_min (le_max_right _ _) hxy.le,min_le_right _ _⟩
  have he (a) (ha : a ∈ Icc x y) : m a = a := by
    rw [show m a = min (max a x) y from rfl,max_eq_left ha.1,min_eq_left ha.2]
  let F := f ∘ m
  have hL : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact (hl.dist_le_mul _ (hr a) _ (hr b)).trans (mul_le_mul_of_nonneg_left
      (by simpa using hm.dist_le_mul a b) K.coe_nonneg)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn
  have hb (a) : ‖F a‖ ≤ Real.toNNReal M :=
    (hM _ (hr a)).trans (Real.le_coe_toNNReal _)
  obtain ⟨u,hy,hu⟩ := bounded_scalar_flow hL hb y
  have h₀ (a) : 0 ≤ F a :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hf _ (hr a)).1
  have hx : F x = 0 := by
    have hi := hf x (left_mem_Icc.mpr hxy.le)
    apply le_antisymm _ (h₀ x)
    rw [show F x = f (m x) from rfl,he _ (left_mem_Icc.mpr hxy.le)]
    simpa using hi.2
  have hu' := monotone_of_hasDerivAt_nonneg hu (fun t => h₀ (u t))
  have ht (t) (ht : t ≤ 0) : u t ∈ Ioc x y :=
    ⟨scalar_nocross hL hx hu (hxy.trans_eq hy.symm) ht,(hu' ht).trans_eq hy⟩
  have hd (t) (hs : t ≤ 0) : HasDerivAt u (f (u t)) t := by
    have hi := hu t
    rwa [show F (u t) = f (u t) from congrArg f (he _ (Ioc_subset_Icc_self (ht _ hs)))] at hi
  exact ⟨u,hy,quadratic_backward hc hy hd (fun t hs => (ht t hs).1) hu'
    (fun a ha => (hf a ha).1),fun t hs => ⟨ht _ hs,hd _ hs⟩⟩


end FoldManifolds
