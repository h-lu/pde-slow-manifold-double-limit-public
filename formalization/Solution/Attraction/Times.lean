module
public import Solution.Attraction.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided passage times and control of the centered path
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}

def stableEnd (p : Data) (σ e : ℝ) := (p.b-σ)/e
def passageEnd (p : Data) (σ e : ℝ) := (p.b+2*σ)/e

namespace PassageSigns
variable (q : PassageSigns p d σ c)
include q

theorem stable_pos (he : 0 < e) : 0 < stableEnd p σ e :=
  div_pos (by linarith [q.small.2,q.sections.1]) he

theorem stable_large (he : e ∈ Ioc 0 (p.b/2)) : 1 ≤ stableEnd p σ e :=
  (le_div_iff₀ he.1).mpr (by linarith [q.small.2,he.2])

theorem stable_before (he : 0 < e) : stableEnd p σ e < passageEnd p σ e :=
  (div_lt_div_iff_of_pos_right he).mpr (by linarith [q.small.1])

theorem passage_test (he : 0 < e) : passageEnd p σ e < testEnd p e :=
  (div_lt_div_iff_of_pos_right he).mpr (by linarith [q.small.2])

theorem late_stop (he : 0 < e) (h : ScalarTrace p e u d η f) (hu : u ≤ testEnd p e)
    (hη : η ≤ c) (ht : 2*d*e < c*σ) : u < passageEnd p σ e := by
  by_contra! hn
  let s := (p.b+σ)/e
  let v := passageEnd p σ e
  have hb := q.sections.1
  have hσ := q.small.1
  have hs : 0 < s := by unfold s; positivity
  have hsv : s < v := (div_lt_div_iff_of_pos_right he).mpr (by linarith)
  have hJ : Icc s v ⊆ Icc 0 u := Icc_subset_Icc hs.le hn
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hsv (h.cont.mono hJ)
    (fun t ht => by
      obtain ⟨_,hh,_⟩ := h.ode t ⟨hs.trans ht.1,ht.2.trans_le hn⟩
      exact hh.differentiableAt.hasDerivAt)
  have hw₀ := hJ (Ioo_subset_Icc_self hw)
  have hm := q.late _ (h.size _ hw₀) (clock p e w)
    ⟨(abs_le.mp (clock_on_test hb he ⟨hw₀.1,hw₀.2.trans hu⟩)).1,by
      have hx := (div_lt_iff₀ he).mp hw.1
      unfold clock; linarith⟩
  obtain ⟨w',hf,hf'⟩ := h.ode w ⟨hs.trans hw.1,hw.2.trans_le hn⟩
  have hh : c ≤ deriv f w := by rw [hf.deriv]; linarith [(abs_le.mp hf').1]
  rw [hw',le_div_iff₀ (sub_pos.mpr hsv)] at hh
  have h₅ : 2*d < c*(v-s) := by
    apply (mul_lt_mul_iff_left₀ he).mp
    convert ht using 1
    unfold v passageEnd s
    field_simp
    ring
  linarith [(abs_le.mp (h.size _ (hJ (left_mem_Icc.mpr hsv.le)))).1,
    (abs_le.mp (h.size _ (hJ (right_mem_Icc.mpr hsv.le)))).2]

theorem times (he : 0 < e) (hy : PhysicalCrossing p n e d σ c r η Y t u)
    (hη : η ≤ c) (ht : 2*d*e < c*σ) :
    stableEnd p σ e < t ∧ u < passageEnd p σ e := by
  refine ⟨?_,q.late_stop he hy.trace hy.test hη ht⟩
  rw [stableEnd,div_lt_iff₀ he]
  have hh := hy.late
  unfold clock at hh
  linarith

end PassageSigns

theorem center_bound (hx : bMean x = clock p e t) :
    aMean (x-meanPath p e t) = aMean x ∧
      ‖x-meanPath p e t-pt (flat (aMean x)) 0‖ ≤ waveSize x := by
  constructor
  · simp [meanPath,aMean,pt]
  · rw [sub_sub,show meanPath p e t+pt (flat (aMean x)) 0 = flatPair (aMean x) (bMean x)
      by simp [meanPath,flatPair,hx,pt_add]]
    exact wave_bound x

theorem AttractionBand.centered (q : AttractionBand p d σ c a L δ N)
    (he : 0 < e) (hy : PhysicalCrossing p n e d σ c r η Y t u)
    (h₀ : aMean (Y 0) < 0) (hη : η ≤ c) (hη' : η ≤ δ/8) (hN : e*N ≤ a*δ)
    (hF : |residual p e (aMean ∘ Y) 0| < δ/2) (hR : d+3*R ≤ p.d) (hr : r ≤ R)
    (hs : s ∈ Icc 0 (stableEnd p σ e)) :
    Attracting p e a L R s ((Y-meanPath p e) s) := by
  have hl := hy.late
  unfold clock at hl
  have hv : σ ≤ clock p e s := by
    unfold clock; linarith [(le_div_iff₀ he).mp hs.2]
  have hi : s ∈ Icc 0 u := ⟨hs.1,hs.2.trans (le_trans
    ((div_le_iff₀ he).mpr (by linarith)) hy.exit.2.le)⟩
  have hh := center_bound (hy.clock_eq _ hi)
  rw [Pi.sub_apply]
  constructor
  · rw [hh.1]
    have hm : |aMean (Y s)| ≤ d := hy.trace.size s hi
    linarith
  · rw [hh.1]
    exact hh.2.trans ((hy.wave s hi).le.trans hr)
  · exact (clock_on_test q.sections.1 he ⟨hi.1,hi.2.trans hy.test⟩).trans
      (by linarith [q.sections.1])
  · rw [hh.1]
    exact q.slope_control he hy.trace hy.test hη hη' hN h₀ hF hi hv

end FoldManifolds
