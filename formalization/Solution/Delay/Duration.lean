module
public import Solution.Relaxation.Compare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic passage estimates on the fold scale
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
variable {f g F G φ ψ Ω φ' ψ' : ℝ → ℝ} {α β γ Δ R₀ ι ρ D₃ D₄ T t₀ t₁ s₀ s₁ : ℝ}
variable {x y : X} {Y Z : Path} {z w z' : W}

def foldScale (e : ℝ) := e^((1:ℝ)/3)

theorem foldScale_pos (he : 0 < e) : 0 < foldScale e := Real.rpow_pos_of_pos he _

theorem foldScale_limit : Tendsto foldScale (𝓝[>] 0) (𝓝 0) := by
  have hf : Continuous (fun x : ℝ => x^((1:ℝ)/3)) :=
    continuous_id'.rpow_const fun _ => Or.inr (by norm_num)
  simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using!
    (hf.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)

theorem foldScale_cube (he : 0 ≤ e) : foldScale e ^ 3 = e := by
  rw [foldScale,← Real.rpow_mul_natCast he,show (1:ℝ)/3*↑(3:ℕ) = 1 by norm_num,Real.rpow_one]

theorem foldScale_sq (he : 0 ≤ e) : foldScale e ^ 2 = e^((2:ℝ)/3) := by
  rw [foldScale,← Real.rpow_mul_natCast he]
  norm_num

theorem foldScale_order (p : Data) (he : e ∈ Ioc (0:ℝ) 1) :
    e ≤ foldScale e ^ 2 ∧ foldScale e ^ 2 ≤ delay p e := by
  rw [foldScale_sq he.1.le]
  exact ⟨unit_rpow (Ioc_subset_Icc_self he) (by norm_num : (2:ℝ)/3 ∈ Ioc (0:ℝ) 1),
    Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (exponent_top _)⟩

theorem quadratic_duration (hy : TimeCurve s t φ ψ) (hst : s < t)
    (hη : 0 < η) (hz : ∀ x ∈ Ioo s t, c*(η^2+(φ x-a)^2) ≤ ψ x) :
    c*η*(t-s) < Real.pi := by
  let F := fun x => Real.arctan ((φ x-a)/η)
  let G := fun x => 1/(1+((φ x-a)/η)^2)*(ψ x/η)
  have hc : ContinuousOn F (Icc s t) :=
    Real.continuous_arctan.comp_continuousOn ((hy.value.sub continuousOn_const).div_const _)
  have hd (x) (hx : x ∈ Ioo s t) : HasDerivAt F (G x) x :=
    (Real.hasDerivAt_arctan _).comp x (((hy.derive _ hx).sub_const a).div_const η)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F G hst hc hd
  have hg : c*η ≤ G x := by
    rw [show G x = (ψ x/η)/(1+((φ x-a)/η)^2) by unfold G; ring,
      le_div_iff₀ (by positivity),le_div_iff₀ hη]
    convert hz _ hx using 1
    field_simp
  have hi := (le_div_iff₀ (sub_pos.mpr hst)).mp (hg.trans_eq he)
  refine hi.trans_lt ?_
  unfold F
  linarith [Real.arctan_lt_pi_div_two ((φ t-a)/η),Real.neg_pi_div_two_lt_arctan ((φ s-a)/η)]

theorem short_window (hy : TimeCurve s t φ ψ) (he : 0 < e) (hc : 0 < c)
    (ht : s ≤ t-Real.pi/c/foldScale e)
    (hfast : ∀ x ∈ Ioo (t-Real.pi/c/foldScale e) t, c*(foldScale e^2+(φ x-a)^2) ≤ ψ x) :
    False := by
  have hη := foldScale_pos he
  have hv := quadratic_duration (hy.restrict ht le_rfl)
    (sub_lt_self _ (by have := Real.pi_pos; positivity)) hη hfast
  rw [sub_sub_cancel] at hv
  exact lt_irrefl _ (hv.trans_eq (by field_simp))

theorem fold_window_time (he : 0 < e) (hc : 0 < c)
    (ht : t ≤ s+Real.pi/c/foldScale e) :
    e*(t-s) ≤ Real.pi/c*foldScale e^2 := by
  have hη := foldScale_pos he
  refine (mul_le_mul_of_nonneg_left
    (show t-s ≤ Real.pi/c/foldScale e by linarith) he.le).trans_eq ?_
  conv => lhs; lhs; rw [← foldScale_cube he.le]
  field_simp


end FoldManifolds
