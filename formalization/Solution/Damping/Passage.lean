module
public import Solution.Damping.Margins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exit through the right side under bounded error in the mean equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}

namespace PassageSigns
variable (q : PassageSigns p d σ c)
include q

theorem rho : p.ρ < d := (le_max_right _ _).trans_lt q.size
theorem width : 0 < d := q.sections.2.1.trans q.rho

theorem no_left (he : 0 < e) (h : ScalarTrace p e u d δ f) (hu : u ≤ testEnd p e)
    (hδ : δ ≤ c) (h₀ : -d < f 0) (ht : t ∈ Icc 0 u) : -d < f t := by
  apply h.lower ht h₀
  intro s hs
  have hv := clock_on_test q.sections.1 he ⟨hs.1,hs.2.trans (ht.2.trans hu)⟩
  exact ⟨q.cont _ _ (by rw [abs_neg,abs_of_pos q.width]) hv,
    lt_of_lt_of_le (by linarith [q.pos]) (q.left _ hv)⟩

theorem early_negative (he : 0 < e) (h : ScalarTrace p e u d δ f) (hu : u ≤ testEnd p e)
    (hδ : δ ≤ c) (h₀ : f 0 < 0) (ht : t ∈ Icc 0 u) (hσ : σ ≤ clock p e t) : f t < 0 := by
  apply h.upper ht h₀
  intro s hs
  have hv := clock_on_test q.sections.1 he ⟨hs.1,hs.2.trans (ht.2.trans hu)⟩
  have hi : σ ≤ clock p e s := hσ.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 he.le) p.b)
  exact ⟨q.cont _ _ (by rw [abs_zero]; exact q.width.le) hv,
    lt_of_le_of_lt (q.early _ ⟨hi,(abs_le.mp hv).2⟩) (by linarith [q.pos])⟩

theorem fast_zone (he : 0 < e) (h : ScalarTrace p e u d δ f) (hu : u ≤ testEnd p e)
    (hδ : δ ≤ c) (h₀ : f 0 < 0) (ht : t ∈ Icc 0 u) (hρ : p.ρ/2 ≤ f t) :
    clock p e t < σ ∧ 2*c ≤ p.R.f (f t,clock p e t,0) := by
  have hs : clock p e t < σ := lt_of_not_ge fun hh =>
    (q.early_negative he h hu hδ h₀ ht hh).not_ge ((half_pos q.sections.2.1).le.trans hρ)
  exact ⟨hs,q.right _ ⟨hρ,(abs_le.mp (h.size _ ht)).2⟩ _
    ⟨(abs_le.mp (clock_on_test q.sections.1 he ⟨ht.1,ht.2.trans hu⟩)).1,hs.le⟩⟩

theorem late_contradiction (he : 0 < e) (h : ScalarTrace p e (testEnd p e) d δ f)
    (hδ : δ ≤ c) (ht : 2*d*e < c*p.b/2) : False := by
  have hb := q.sections.1
  let s := 3*p.b/(2*e)
  have hs : 0 < s := by unfold s; positivity
  have hst : s < testEnd p e := by unfold s testEnd; field_simp; linarith
  have hJ := Icc_subset_Icc_left (b := testEnd p e) hs.le
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hst (h.cont.mono hJ)
    (fun t ht => by
      obtain ⟨_,hh,_⟩ := h.ode t ⟨hs.trans ht.1,ht.2⟩
      exact hh.differentiableAt.hasDerivAt)
  have hm := q.late _ (h.size v (hJ (Ioo_subset_Icc_self hv))) (clock p e v)
    ⟨(abs_le.mp (clock_on_test hb he (hJ (Ioo_subset_Icc_self hv)))).1,by
      have hx := (div_lt_iff₀ (by positivity : 0 < 2*e)).mp hv.1
      unfold clock; linarith [q.small.2]⟩
  obtain ⟨w,hw,hw'⟩ := h.ode v ⟨hs.trans hv.1,hv.2⟩
  have hh : c ≤ deriv f v := by rw [hw.deriv]; linarith [(abs_le.mp hw').1]
  rw [hv',le_div_iff₀ (sub_pos.mpr hst)] at hh
  have h₅ : 2*d < c*(testEnd p e-s) := by
    apply (mul_lt_mul_iff_left₀ he).mp
    convert ht using 1
    unfold testEnd s
    field_simp
    ring
  linarith [(abs_le.mp (h.size s ⟨hs.le,hst.le⟩)).1,
    (abs_le.mp (h.size _ (right_mem_Icc.mpr (hs.trans hst).le))).2]

end PassageSigns

end FoldManifolds

