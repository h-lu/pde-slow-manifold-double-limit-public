module
public import Solution.Scalar.Partials
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform scalar box and quantitative fold estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- A single radius and the same derivative bounds for all reactions in a budget. -/
structure BoxSize (b C A : ℝ) : Prop where
  pos : 0 < A
  fits : A ≤ b
  small : A < 1/8
  first : C*A < 1/8
  second : C*(C*A) < 1/8

theorem exists_box_size {b : ℝ} (hb : 0 < b) (C : ℝ) : ∃ A, BoxSize b C A := by
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>] 0, C*a < 1/8 :=
    ((show ContinuousAt (fun a : ℝ => C*a) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ a : ℝ in 𝓝[>] 0, C*(C*a) < 1/8 :=
    ((show ContinuousAt (fun a : ℝ => C*(C*a)) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds,h₁,h₂]
    with a ha h₀ h₁ h₂ h₃
  exact ⟨ha,h₀.le,h₁,h₂,h₃⟩

structure ScalarBox (R : Reaction) (b C A : ℝ) (l : ℕ) : Prop where
  germ : Admissible R
  budget : Budget l b C R
  order : 3 ≤ l
  size : BoxSize b C A

variable {R : Reaction} {l : ℕ} {b C A a v e : ℝ} {x : BoxPoint}

namespace ScalarBox
variable (h : ScalarBox R b C A l)
include h

theorem pos : 0 < A := h.size.pos
theorem cost_pos : 0 < C := h.budget.2.1
theorem smooth (hx : ‖x‖ ≤ A) : ContDiffAt ℝ ∞ R.f x ∧ ContDiffAt ℝ ∞ R.g x :=
  h.budget.2.2.1 _ (mem_closedBall_zero_iff.mpr (hx.trans h.size.fits))

theorem Fu (hx : ‖x‖ ≤ A) : |fu R x| ≤ C*A := by
  have hi := h.budget.fu_lipschitz h.order (mem_closedBall_zero_iff.mpr (hx.trans h.size.fits))
    (mem_closedBall_self h.budget.1.le)
  rw [h.germ.jets.1,sub_zero,sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hx h.cost_pos.le)

theorem Fv (hx : ‖x‖ ≤ A) : fv R x ∈ Icc (-(5/4)) (-(3/4)) := by
  have hi := h.budget.fv_lipschitz h.order (mem_closedBall_zero_iff.mpr (hx.trans h.size.fits))
    (mem_closedBall_self h.budget.1.le)
  rw [h.germ.jets.2.1,sub_zero] at hi
  have he := hi.trans (mul_le_mul_of_nonneg_left hx h.cost_pos.le)
  rw [abs_le] at he
  constructor <;> linarith [h.size.first]

theorem Fuu (hx : ‖x‖ ≤ A) : fuu R x ∈ Icc (3/2) (5/2) := by
  have hi := h.budget.fuu_lipschitz h.order (mem_closedBall_zero_iff.mpr (hx.trans h.size.fits))
    (mem_closedBall_self h.budget.1.le)
  rw [h.germ.jets.2.2,sub_zero] at hi
  have he := hi.trans (mul_le_mul_of_nonneg_left hx h.cost_pos.le)
  rw [abs_le] at he
  constructor <;> linarith [h.size.first]

theorem axial (ha : |a| ≤ A) :
    R.f (a,0,0) ∈ Icc (3/4*a^2) (5/4*a^2) := by
  by_cases h₀ : 0 = a
  · subst a; simp [h.germ.zero]
  have hs : ∀ t ∈ uIcc 0 a, ‖(t,(0:ℝ),(0:ℝ))‖ ≤ A := by
    intro t ht
    have ht' : |t| ≤ A := abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by simp [h.pos.le]))
      (abs_le.mp ha) ht)
    simpa using ht'
  let f := fun t : ℝ => R.f (t,0,0)
  have hc : ContDiffOn ℝ ((1:ℕ)+1 : ℕ∞ω) f (uIcc 0 a) := by
    intro t ht
    exact (((h.smooth (hs t ht)).1.comp t
      (by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ => (u,(0:ℝ),(0:ℝ))) t)).of_le
      (by simp)).contDiffWithinAt
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h₀ hc
  have hs₀ : ContDiffAt ℝ ∞ f 0 := (h.smooth (hs _ left_mem_uIcc)).1.comp (f := fun t : ℝ => (t,(0:ℝ),(0:ℝ))) 0
    (by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ => (u,(0:ℝ),(0:ℝ))) 0)
  have hst := hs t (uIoo_subset_uIcc_self ht)
  rw [taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h₀)
      (hs₀.of_le (by simp)) left_mem_uIcc, iteratedDeriv_one,
    show f 0 = 0 from h.germ.zero,show deriv f 0 = 0 from h.germ.normalization.2.1] at he
  norm_num [Nat.factorial, f] at he
  rw [iteratedDeriv_u_eq (h.smooth hst).1] at he
  obtain ⟨h₁,h₂⟩ := h.Fuu hst
  rw [he]
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg a)]

theorem variation_v (ha : |a| ≤ A) {v₁ v₂ : ℝ}
    (h₁ : -A ≤ v₁) (h₂ : v₂ ≤ A) (hv : v₁ ≤ v₂) :
    R.f (a,v₂,0) - R.f (a,v₁,0) ∈ Icc (-(5/4)*(v₂-v₁)) (-(3/4)*(v₂-v₁)) := by
  rcases hv.eq_or_lt with h₀|h₀
  · simp [h₀]
  have hm : ∀ t ∈ Icc v₁ v₂, ‖(a,t,(0:ℝ))‖ ≤ A := by
    intro t ht
    exact (box_norm _ _ _ _).mpr ⟨ha,abs_le.mpr ⟨h₁.trans ht.1,ht.2.trans h₂⟩,
      by simp [h.pos.le]⟩
  have hd := fun t ht => hasDerivAt_fast_v (h.smooth (hm t ht)).1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun z => R.f (a,z,0))
    (fun z => fv R (a,z,0)) h₀ (fun z hz => (hd _ hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  obtain ⟨hlo,hup⟩ := h.Fv (hm t (Ioo_subset_Icc_self ht))
  rw [← (eq_div_iff (sub_pos.mpr h₀).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_right hup (sub_nonneg.mpr hv)⟩

theorem neg_fu_axis (ha : a ∈ Ico (-A) 0) : fu R (a,0,0) ≤ (3/2)*a := by
  have hm : ∀ t ∈ Icc a 0, ‖(t,(0:ℝ),(0:ℝ))‖ ≤ A := by
    intro t ht
    simpa using (abs_le.mpr ⟨ha.1.trans ht.1,ht.2.trans h.pos.le⟩ : |t| ≤ A)
  have hd := fun t ht => hasDerivAt_fu_u (h.smooth (hm t ht)).1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun z => fu R (z,0,0))
    (fun z => fuu R (z,0,0)) ha.2 (fun z hz => (hd _ hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  have h₀ : fu R (0,0,0) = 0 := h.germ.jets.1
  rw [h₀,eq_div_iff (sub_pos.mpr ha.2).ne'] at he
  linarith [mul_le_mul_of_nonpos_right (h.Fuu (hm _ (Ioo_subset_Icc_self ht))).1 ha.2.le]

theorem neg_fu (ha : a ∈ Ico (-A) 0) (hv : |v| ≤ A) (he : |e| ≤ |v|) :
    fu R (a,v,e) ≤ (3/2)*a + C*|v| := by
  have ha' : |a| ≤ A := abs_le.mpr ⟨ha.1,ha.2.le.trans h.pos.le⟩
  have hx : (a,v,e) ∈ closedBall (0 : BoxPoint) b :=
    mem_cube.mpr ⟨ha'.trans h.size.fits,hv.trans h.size.fits,he.trans (hv.trans h.size.fits)⟩
  have hy : (a,(0:ℝ),(0:ℝ)) ∈ closedBall (0 : BoxPoint) b := by simpa using ha'.trans h.size.fits
  have ht := h.budget.fu_lipschitz h.order hx hy
  have he' : ‖(a,v,e) - (a,(0:ℝ),(0:ℝ))‖ = |v| := by
    simp [Prod.norm_def, Real.norm_eq_abs, max_eq_left he]
  rw [he',abs_le] at ht
  linarith [h.neg_fu_axis ha]

/-- Existence and uniqueness in the *entire* slow interval. -/
theorem vertical_root (ha : |a| ≤ A) :
    ∃ z : ℝ, |z| < A ∧ R.f (a,z,0) = 0 ∧
      ∀ v, |v| ≤ A → (R.f (a,v,0) = 0 ↔ v = z) := by
  have hA := h.pos
  obtain ⟨h₁,h₂⟩ := h.axial ha
  have hv₁ := (h.variation_v ha (le_refl (-A)) hA.le (neg_nonpos.mpr hA.le)).2
  have hv₂ := (h.variation_v ha (neg_nonpos.mpr hA.le) (le_refl A) hA.le).2
  have h₃ : 0 < R.f (a,-A,0) := by linarith [sq_nonneg a]
  have h₄ : R.f (a,A,0) < 0 := by
    nlinarith [sq_le_sq.mpr (ha.trans (le_abs_self _)),h.size.small]
  let f := fun z => R.f (a,z,0)
  have hc : ContinuousOn f (Icc (-A) A) := by
    intro z hz
    exact (hasDerivAt_fast_v (h.smooth ((box_norm _ _ _ _).mpr
      ⟨ha,abs_le.mpr hz,by simp [hA.le]⟩)).1).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Ioo' (neg_le_self hA.le) hc (show 0 ∈ Ioo (f A) (f (-A))
    from ⟨h₄,h₃⟩)
  refine ⟨z,abs_lt.mpr hz,hfz,fun v hv => ⟨fun h' => ?_,fun h' => h' ▸ hfz⟩⟩
  have hi : StrictAntiOn f (Icc (-A) A) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (fun t ht => ?_)
    have ht' : ‖(a,t,(0:ℝ))‖ ≤ A :=
      (box_norm _ _ _ _).mpr ⟨ha,abs_le.mpr (interior_subset ht),by simp [hA.le]⟩
    exact (hasDerivAt_fast_v (h.smooth ht').1).deriv.trans_le (h.Fv ht').2 |>.trans_lt
      (by norm_num)
  exact hi.injOn (abs_le.mp hv) (Ioo_subset_Icc_self hz) (h'.trans hfz.symm)
end ScalarBox

end FoldManifolds

