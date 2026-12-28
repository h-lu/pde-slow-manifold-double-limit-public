module
public import Solution.Fold.Horizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform lower curvature bound and a zero of the horizontal derivative
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}

theorem FrozenPlan.curvature_floor (d : FrozenPlan p K) :
    ∃ m > 0, ∀ a ∈ Icc (-d.A) d.A, m ≤ iteratedDeriv 2 d.b a := by
  refine compact_floor isCompact_Icc (nonempty_Icc.mpr (neg_le_self d.apos.le))
    (fun a ha => ?_) (fun a ha => (d.scalar.graph a ha).2.2.1)
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  have hh := (d.scalar.graph a ha).2.1.derivWithin (m := 1) (by norm_num)
  exact (hh.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt

structure FoldPlan (d : FrozenPlan p K) extends ZeroPlan d where
  rad : ℝ
  c : ℝ
  rpos : 0 < rad
  sub : rad ≤ Z
  cpos : 0 < c
  curvature : ∀ n a, |a| < d.A → ∀ z, ‖z‖ < rad →
    c ≤ horizontal (horizontal (d.B n)) (par a z)
  anchor : ∀ n z, ‖z‖ < rad → |horizontal (d.B n) (par 0 z)| ≤ C*‖z‖^2
  base : ∀ n, d.B n (par 0 0) = 0
  small : C*rad^2 < c*(d.A/4)

theorem ZeroPlan.fold (h : ZeroPlan d) (hr : Admissible p.R) : Nonempty (FoldPlan d) := by
  obtain ⟨m,hm,he⟩ := d.curvature_floor
  have hp := d.apos
  have ha : ∀ᶠ r in 𝓝 (0:ℝ), h.C*r < m/2 :=
    (continuous_const.mul continuous_id' : Continuous (fun t => h.C*t)).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hm))
  have hb : ∀ᶠ r in 𝓝 (0:ℝ), h.C*r^2 < m/2*(d.A/4) :=
    (show Continuous (fun t : ℝ => h.C*t^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
                       positivity))
  obtain ⟨r,⟨⟨h₁,h₂⟩,h₃⟩,h₀⟩ := (((ha.and hb).and (gt_mem_nhds h.range.1)).filter_mono
    nhdsWithin_le_nhds |>.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)).exists
  have h₄ : r < h.Z := h₃
  obtain ⟨hb,hd⟩ := d.scalar.bottom hr
  refine ⟨h,r,m/2,h₀,h₄.le,half_pos hm,fun n a ha z hz => ?_,fun n z hz => ?_,fun n => ?_,h₂⟩
  · have hc := h.curvature_difference n ha (hz.trans h₄)
    linarith [(abs_le.mp hc).1,he _ (abs_le.mp ha.le),mul_lt_mul_of_pos_left hz h.pos]
  · simpa [hd.deriv] using h.slope_difference n (show |(0:ℝ)| < d.A by simpa) (hz.trans h₄)
  · rw [h.flat _ (by simpa using d.apos),hb]

namespace FoldPlan
variable (h : FoldPlan d) {a a' : ℝ} {z : W} {n : ℕ}

theorem inside (ha : |a| < d.A) (hz : ‖z‖ < h.rad) :
    par a z ∈ meanDomain d.A h.Z := ⟨ha,hz.trans_le h.sub⟩

theorem slope_increase (n : ℕ) (hz : ‖z‖ < h.rad) (ha : |a| < d.A) (ha' : |a'| < d.A)
    (haa : a ≤ a') :
    h.c*(a'-a) ≤ horizontal (d.B n) (par a' z) - horizontal (d.B n) (par a z) := by
  let f := fun a => horizontal (d.B n) (par a z)
  have hd (x) (hx : x ∈ Ioo (-d.A) d.A) :
      HasDerivAt f (horizontal (horizontal (d.B n)) (par x z)) x :=
    horizontal_deriv (h.jets n).horizontal (h.inside (abs_lt.mpr hx) hz)
  exact (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸
      h.curvature n x (abs_lt.mpr (interior_subset hx)) z hz)
    a (abs_lt.mp ha) a' (abs_lt.mp ha') haa

theorem minimum_exists (n : ℕ) (hz : ‖z‖ < h.rad) :
    ∃ a, |a| < d.A ∧ horizontal (d.B n) (par a z) = 0 := by
  have hp := d.apos
  have h₀ : |(0:ℝ)| < d.A := by simpa
  have h₁ : |-(d.A/2)| < d.A := by rw [abs_neg,abs_of_pos (by positivity)]; linarith
  have h₂ : |d.A/2| < d.A := by rw [abs_of_pos (by positivity)]; linarith
  have he := h.anchor n z hz
  have hl := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
    h.pos.le).trans_lt h.small
  have hh := mul_pos h.cpos hp
  have hI : Icc (-(d.A/2)) (d.A/2) ⊆ Ioo (-d.A) d.A :=
    fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc : ContinuousOn (fun a => horizontal (d.B n) (par a z)) (Icc (-(d.A/2)) (d.A/2)) :=
    fun _ ht => (horizontal_deriv (h.jets n).horizontal
      (h.inside (abs_lt.mpr (hI ht)) hz)).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hf⟩ := intermediate_value_Icc (show -(d.A/2) ≤ d.A/2 by linarith) hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨by linarith [(abs_le.mp he).2,h.slope_increase n hz h₁ h₀ (by linarith)],
      by linarith [(abs_le.mp he).1,h.slope_increase n hz h₀ h₂ (by linarith)]⟩)
  exact ⟨a,abs_lt.mpr (hI ha),hf⟩

end FoldPlan

end FoldManifolds
