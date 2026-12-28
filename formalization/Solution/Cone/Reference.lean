module
public import Solution.Cone.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual clock remains near the reference clock, uniformly on the full passage
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

theorem ScalarTrace.no_fall (h : ScalarTrace p e u d η φ)
    (hs : s ∈ Icc 0 t) (ht : t ≤ u)
    (hd : ∀ r ∈ Icc s t, ContDiffAt ℝ ∞ p.R.f (φ t,clock p e r,0) ∧
      η < p.R.f (φ t,clock p e r,0)) : φ s ≤ φ t := by
  by_contra! hn
  have hh := strict_barrier (h.cont.neg.mono (Icc_subset_Icc hs.1 ht)) (neg_lt_neg hn)
  suffices -φ t < -φ t from (lt_irrefl _ this)
  refine hh ?_ t (right_mem_Icc.mpr hs.2)
  intro r hr he
  obtain ⟨hc,hv⟩ := hd r (Ioc_subset_Icc_self hr)
  have hx : φ r = φ t := neg_injective he
  rw [← hx] at hc hv
  filter_upwards [h.left_ode ⟨hs.1.trans_lt hr.1,hr.2.trans ht⟩ hc hv] with z hz
  obtain ⟨w,hw,hw'⟩ := hz
  exact ⟨_,hw.neg,by linarith [(abs_lt.mp hw').1]⟩

namespace IdealSigns
variable (m₀ : IdealSigns p A δ c B) (q : ScalarSections p A V B)
  (hr : Admissible p.R) (he : 0 < e) (hδ : 0 < δ)
  (h : ScalarTrace p e u d η φ) (hd : d ≤ A) (hu : u ≤ testEnd p e) (hη : η ≤ c)
  (hi : |p.b - idealClock B (φ 0)| < δ)
include m₀ q hr he hδ h hd hu hη hi

omit hδ in
theorem ahead (ht : t ∈ Icc 0 u) :
    clock p e t < idealClock B (φ t)+δ := by
  by_contra! hh
  let x := min (φ t) 0
  have hx := q.ideal_mem ((h.size _ ht).trans hd)
  have hx' : x ∈ Icc (-A) 0 := ⟨hx.1,min_le_right _ _⟩
  have heq : idealClock B x = idealClock B (φ t) := by simp [idealClock,x]
  have h₁ : φ 0 < x := by
    by_contra! hn
    have hv := q.ideal_antitone hr hx (abs_le.mp ((h.size 0
      (left_mem_Icc.mpr (ht.1.trans ht.2))).trans hd)) hn
    rw [heq] at hv
    unfold clock at hh
    linarith [mul_nonneg he.le ht.1,(abs_lt.mp hi).2]
  refine (h.upper ht h₁ ?_).not_ge (min_le_left _ _)
  intro r hy
  have hv := clock_on_test q.sections.1 he ⟨hy.1,hy.2.trans (ht.2.trans hu)⟩
  have hl : clock p e t ≤ clock p e r := sub_le_sub_left (mul_le_mul_of_nonneg_left hy.2 he.le) _
  refine ⟨((q.graph _ hx).2.2.2 _ (abs_le.mp (hv.trans q.vertical.le))).1,?_⟩
  exact (m₀.upper x hx' _ hv (by rw [heq]; exact hh.trans hl)).trans_lt (by linarith [m₀.pos])

theorem behind (hsmall : 2*d*e < c*δ) (ht : t ∈ Icc 0 u) :
    idealClock B (φ t) < clock p e t + 2*δ := by
  by_contra! hn
  let z := max 0 (t-δ/e)
  have hz : 0 ≤ z := le_max_left _ _
  have hz' : z ≤ t := max_le ht.1 (sub_le_self _ (div_pos hδ he).le)
  have hv (s) (hs : s ∈ Icc z t) := clock_on_test q.sections.1 he
    ⟨hz.trans hs.1,hs.2.trans (ht.2.trans hu)⟩
  have hs (s) (hr' : s ∈ Icc z t) : clock p e s+δ ≤ idealClock B (φ t) := by
    have hh : t-s ≤ δ/e := sub_le_comm.mp ((le_max_right _ _).trans hr'.1)
    unfold clock at hn ⊢
    linarith [(le_div_iff₀ he).mp hh]
  have hx := (h.size _ ht).trans hd
  have hy (s) (hr' : s ∈ Icc z t) : φ s ≤ φ t := by
    refine h.no_fall ⟨hz.trans hr'.1,hr'.2⟩ ht.2 (fun r hi => ?_)
    have hI := Icc_subset_Icc_left hr'.1 hi
    exact ⟨((q.graph _ (abs_le.mp hx)).2.2.2 _ (abs_le.mp ((hv r hI).trans q.vertical.le))).1,
      lt_of_lt_of_le (by linarith [m₀.pos]) (m₀.lower _ hx _ (hv r hI) (hs _ hI))⟩
  have hp : 0 < t-δ/e := by
    by_contra! hh
    have h₀ : (0:ℝ) ∈ Icc z t := ⟨max_le le_rfl hh,ht.1⟩
    have hh' := q.ideal_antitone hr (abs_le.mp ((h.size 0
      (left_mem_Icc.mpr (ht.1.trans ht.2))).trans hd)) (abs_le.mp hx) (hy _ h₀)
    have hi' := hs 0 h₀
    rw [clock,mul_zero,sub_zero] at hi'
    linarith [(abs_lt.mp hi).1]
  have heq : z = t-δ/e := max_eq_right hp.le
  have hzt : z < t := heq.trans_lt (sub_lt_self _ (div_pos hδ he))
  have hI : Icc z t ⊆ Icc 0 u := Icc_subset_Icc hz ht.2
  have hh (r) (hu' : r ∈ Ioo z t) := h.ode r ⟨hz.trans_lt hu'.1,hu'.2.trans_le ht.2⟩
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hzt (h.cont.mono hI)
    (fun r hs => by
      obtain ⟨_,hg,_⟩ := hh r hs
      exact hg.differentiableAt.hasDerivAt)
  have hw₀ := Ioo_subset_Icc_self hw
  have hw₁ := (h.size w (hI hw₀)).trans hd
  have hw₂ := q.ideal_antitone hr (abs_le.mp hw₁) (abs_le.mp hx) (hy _ hw₀)
  have hm := m₀.lower _ hw₁ _ (hv _ hw₀) ((hs _ hw₀).trans hw₂)
  obtain ⟨v,hf,hf'⟩ := hh _ hw
  have h₄ : c ≤ deriv φ w := by rw [hf.deriv]; linarith [(abs_le.mp hf').1]
  rw [hw',le_div_iff₀ (sub_pos.mpr hzt)] at h₄
  have ht' : 2*d < c*(t-z) := by
    rw [heq,sub_sub_cancel,← mul_div_assoc,lt_div_iff₀ he]; exact hsmall
  linarith [(abs_le.mp (h.size z ⟨hz,hz'.trans ht.2⟩)).1,(abs_le.mp (h.size t ht)).2]

end IdealSigns


theorem ScalarSections.reference (q : ScalarSections p A V B) (hr : Admissible p.R)
    (hd : d ≤ A) (hδ : 0 < δ) :
    ∃ s > 0, ∀ e ∈ Ioc 0 s, ∀ u ≤ testEnd p e, ∀ η ≤ s, ∀ φ,
      ScalarTrace p e u d η φ → |φ 0-ub p| < s →
        ∀ t ∈ Icc 0 u, |clock p e t-idealClock B (φ t)| < δ := by
  have hh : 0 < δ/2 := half_pos hδ
  obtain ⟨c,hc⟩ := q.ideal_signs hr hh
  have h₀ := q.ideal_cont ((le_max_left _ _).trans q.upper.le)
  obtain ⟨s,hs,hs'⟩ := Metric.continuousAt_iff.mp h₀ _ hh
  have hi : ∀ᶠ z in 𝓝[>] (0:ℝ), 2*d*z < c*(δ/2) :=
    ((show Continuous (fun z : ℝ => 2*d*z) by fun_prop).continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (by simpa using mul_pos hc.pos hh))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := ((eventually_smaller hi).and
    (show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioc 0 (min c s) from Ioc_mem_nhdsGT (lt_min hc.pos hs))).exists
  refine ⟨r,hr₁,fun e he u hu η hη φ h hx t ht => ?_⟩
  have hF := hs' (show dist (φ 0) (ub p) < s from by
    rw [Real.dist_eq]; exact hx.trans_le (hr₂.trans (min_le_right _ _)))
  rw [q.ideal_root,dist_comm,Real.dist_eq] at hF
  have he' := hη.trans (hr₂.trans (min_le_left _ _))
  have ha := hc.ahead q hr he.1 h hd hu he' hF ht
  have hb := hc.behind q hr he.1 hh h hd hu he' hF (hr₀ _ he) ht
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end FoldManifolds
