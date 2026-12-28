module
public import Solution.Alignment.Earlier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area between the mean traces as a function of the largest clock discrepancy
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}

theorem shifted_area (hf : Continuous φ) (hb : ∀ x, |φ x| ≤ b) (hd : 0 ≤ d) (hu : τ ≤ u)
    (hc : ContinuousOn ψ (Icc τ u)) (hg : ∀ x ∈ Icc τ u, ψ x ≤ φ (x+d)-φ x) :
    (∫ r in τ..u, ψ r) ≤ 2*b*d := by
  have hs := hf.comp (continuous_id.add (continuous_const (y := d)))
  have hi (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hj (a b : ℝ) : IntervalIntegrable (fun x => φ (x+d)) volume a b :=
    hs.intervalIntegrable _ _
  refine (intervalIntegral.integral_mono_on hu (hc.intervalIntegrable_of_Icc hu)
    ((hj τ u).sub (hi τ u)) hg).trans ?_
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi τ (τ+d)) (hi (τ+d) (u+d))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi τ u) (hi u (u+d))
  have h₃ := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd)
    (hi u (u+d)) intervalIntegrable_const (fun x _ => (abs_le.mp (hb x)).2)
  have h₄ := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd)
    intervalIntegrable_const (hi τ (τ+d)) (fun x _ => (abs_le.mp (hb x)).1)
  rw [intervalIntegral.integral_sub (hj τ u) (hi τ u),intervalIntegral.integral_comp_add_right]
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

def clampTime (a b x : ℝ) := max a (min b x)

theorem clamp_mem (hab : a ≤ b) (x : ℝ) : clampTime a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem clamp_eq (hx : v ∈ Icc a b) : clampTime a b v = v := by
  rw [clampTime,min_eq_right hx.2,max_eq_right hx.1]

theorem le_clamp (hx : v ∈ Icc a b) (h : v ≤ t) : v ≤ clampTime a b t :=
  (le_min hx.2 h).trans (le_max_right _ _)

theorem clamp_cont (a b : ℝ) : Continuous (clampTime a b) := by unfold clampTime; fun_prop

def lowerTrace (a u u' : ℝ) (Y Z : Path) (x : ℝ) :=
  min (aMean (Y (clampTime a u x))) (aMean (Z (clampTime a u' x)))

def meanDistance (Y Z : Path) (x : ℝ) := |aMean (Y x)-aMean (Z x)|

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

theorem trace_cont : Continuous (lowerTrace (3*a/e) u u' Y Z) :=
  (h.first.rise.value.comp_continuous (clamp_cont _ _)
    fun _ => clamp_mem h.first.in_range _).inf
      (h.second.rise.value.comp_continuous (clamp_cont _ _) fun _ => clamp_mem h.second.in_range _)

theorem trace_size (x : ℝ) : |lowerTrace (3*a/e) u u' Y Z x| ≤ z.d := by
  have hl := h.first.trace.size _ (Icc_subset_Icc_left h.first.positive_start.le
    (clamp_mem h.first.in_range x))
  have hr := h.second.trace.size _ (Icc_subset_Icc_left h.second.positive_start.le
    (clamp_mem h.second.in_range x))
  exact abs_le.mpr ⟨le_min (abs_le.mp hl).1 (abs_le.mp hr).1,(min_le_left _ _).trans (abs_le.mp hl).2⟩

theorem trace_gap (hv : v ∈ Icc τ t) (hd : |timeSlip e φ v| ≤ d) :
    meanDistance Y Z (earlier φ v) ≤ lowerTrace (3*a/e) u u' Y Z (earlier φ v+d/e)
      - lowerTrace (3*a/e) u u' Y Z (earlier φ v) := by
  have hi : |φ v-v| ≤ d/e := by
    rw [le_div_iff₀ h.first.rate,mul_comm]
    simpa only [timeSlip,abs_mul,abs_of_pos h.first.rate] using hd
  have hv' : max v (φ v) ≤ earlier φ v+d/e := by
    unfold earlier
    rcases le_total v (φ v) with hh|hh
    · rw [max_eq_right hh,min_eq_left hh]; linarith [(abs_le.mp hi).2]
    · rw [max_eq_left hh,min_eq_right hh]; linarith [(abs_le.mp hi).1]
  have hy := h.first.rise.change.mono.monotoneOn (h.main hv) (clamp_mem h.first.in_range _)
    (le_clamp (h.main hv) ((le_max_left _ _).trans hv'))
  have hz := h.second.rise.change.mono.monotoneOn (h.other hv) (clamp_mem h.second.in_range _)
    (le_clamp (h.other hv) ((le_max_right _ _).trans hv'))
  rw [meanDistance,lowerTrace,lowerTrace,clamp_eq (h.early_left hv),clamp_eq (h.early_right hv)]
  have he := le_min hy ((h.equal _ hv).trans_le hz)
  rw [abs_sub_comm,← max_sub_min_eq_abs,h.early_mean hv]
  exact sub_le_sub he le_rfl

end Aligned


theorem meanDistance_cont (hY : ContinuousOn (aMean ∘ Y) (Icc 0 u))
    (hZ : ContinuousOn (aMean ∘ Z) (Icc 0 u')) (hs : 0 ≤ s) (ht : t ≤ min u u') :
    ContinuousOn (meanDistance Y Z) (Icc s t) :=
  ((hY.mono (Icc_subset_Icc hs (le_min_iff.mp ht).1)).sub
    (hZ.mono (Icc_subset_Icc hs (le_min_iff.mp ht).2))).abs

theorem Aligned.area (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
    (hv : v ∈ Icc τ t) (hd : ∀ w ∈ Icc τ v, |timeSlip e φ w| ≤ d) :
    e * (∫ x in min τ τ'..earlier φ v, meanDistance Y Z x) ≤ 2*z.d*d := by
  let j := h.change.earlier.restrict (left_mem_Icc.mpr h.change.order) hv
  have hi : TimeChange τ v (min τ τ') (earlier φ v) (earlier φ) := by
    rwa [h.change.earlier.left] at j
  have h₀ := (abs_nonneg _).trans (hd _ (right_mem_Icc.mpr hv.1))
  have hc := meanDistance_cont h.first.trace.cont h.second.trace.cont
    (h.first.positive_start.le.trans h.early_start) (h.early hv).2
  rw [mul_comm,← le_div_iff₀ h.first.rate,mul_div_assoc]
  refine shifted_area h.trace_cont h.trace_size (div_nonneg h₀ h.first.rate.le) hi.order' hc ?_
  intro x hx
  obtain ⟨w,hw,rfl⟩ := hi.onto hx
  exact h.trace_gap (Icc_subset_Icc_right hv.2 hw) (hd _ hw)


end FoldManifolds
