module
public import Solution.Scalar.Germ
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation away from a compact set with control of a finite jet
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

namespace Extension

variable {n m : ℕ} {ε δ : ℝ} {K : Set BoxPoint} {f g : Scalar}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {F : BoxPoint → V}

def mollify (φ : ContDiffBump (0 : BoxPoint)) (F : BoxPoint → V) :=
  convolution (φ.normed .addHaar) F (ContinuousLinearMap.lsmul ℝ ℝ) .addHaar

omit [CompleteSpace V] in
theorem mollify_smooth (φ : ContDiffBump (0 : BoxPoint)) (hc : Continuous F) :
    ContDiff ℝ ∞ (mollify φ F) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hc.locallyIntegrable

omit [CompleteSpace V] in
theorem mollify_deriv (φ : ContDiffBump (0 : BoxPoint)) (hc : HasCompactSupport F)
    (hf : ContDiff ℝ 1 F) :
    fderiv ℝ (mollify φ F) = mollify φ (fderiv ℝ F) := by
  funext x
  have eq : (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).precompR BoxPoint =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ =>
      ContinuousLinearMap.ext fun _ => rfl
  have h := (hc.hasFDerivAt_convolution_right (μ := Measure.addHaar) (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ.continuous_normed (μ := Measure.addHaar)).locallyIntegrable hf x).fderiv
  rw [eq] at h
  exact h

theorem mollify_near (hc : HasCompactSupport F) (hf : Continuous F) (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : BoxPoint), φ.rOut ≤ δ →
      ∀ x, ‖(mollify φ F - F) x‖ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) ε hε
  refine ⟨δ,hδ,fun φ hφ x => ?_⟩
  rw [Pi.sub_apply,← dist_eq_norm]
  exact ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable
    (φ := φ) (μ := Measure.addHaar) fun y hy => (hd (lt_of_lt_of_le hy hφ)).le

theorem mollify_jets (n : ℕ) (hc : HasCompactSupport F) (hf : ContDiff ℝ n F) (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : BoxPoint), φ.rOut ≤ δ →
      ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (mollify φ F - F) x‖ ≤ ε := by
  induction n generalizing V with
  | zero =>
    obtain ⟨δ,hδ,hd⟩ := mollify_near hc hf.continuous hε
    exact ⟨δ,hδ,fun φ hφ k hk x => by
      rw [Nat.eq_zero_of_le_zero hk,norm_iteratedFDeriv_zero]
      exact hd φ hφ x⟩
  | succ n ih =>
    obtain ⟨δ,hδ,hd⟩ := mollify_near hc hf.continuous hε
    rw [Nat.cast_succ] at hf
    have hf₁ : ContDiff ℝ 1 F := hf.of_le (le_add_self)
    obtain ⟨r,hr,he⟩ := ih (hc.fderiv ℝ) (contDiff_succ_iff_fderiv.mp hf).2.2
    refine ⟨min δ r,lt_min hδ hr,fun φ hφ k hk x => ?_⟩
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      exact hd φ (le_min_iff.mp hφ).1 x
    have h : fderiv ℝ (mollify φ F - F) = mollify φ (fderiv ℝ F) - fderiv ℝ F := by
      rw [← mollify_deriv φ hc hf₁]
      funext y
      exact fderiv_sub ((mollify_smooth φ hf.continuous).differentiable (by simp) y)
        (hf₁.differentiable one_ne_zero y)
    rw [← norm_iteratedFDeriv_fderiv,h]
    exact he φ (le_min_iff.mp hφ).2 k (Nat.le_of_succ_le_succ hk) x


theorem smooth_error (hc : HasCompactSupport f) (hf : ContDiff ℝ n f) (hK : IsCompact K)
    (hz : ∀ x ∈ K, f =ᶠ[𝓝 x] 0) (hε : 0 < ε) :
    ∃ g : Scalar, ContDiff ℝ ∞ g ∧ (∀ x ∈ K, g =ᶠ[𝓝 x] 0) ∧
      ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (g - f) x‖ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := mollify_jets n hc hf hε
  obtain ⟨r,hr,he⟩ := hK.exists_thickening_subset_open
    (show IsClosed (tsupport f) from isClosed_closure).isOpen_compl (fun x hx => notMem_tsupport_iff_eventuallyEq.mpr (hz x hx))
  have h : 0 < min δ (r/2) := lt_min hδ (half_pos hr)
  let φ : ContDiffBump (0 : BoxPoint) := ⟨_,_,half_pos h,half_lt_self h⟩
  refine ⟨mollify φ f,mollify_smooth φ hf.continuous,?_,hd φ (min_le_left _ _)⟩
  intro x hx
  have hf₀ : ∀ y ∈ ball x r, f y = 0 := fun y hy =>
    (notMem_tsupport_iff_eventuallyEq.mp (he (mem_thickening_iff.mpr ⟨x,hx,hy⟩))).eq_of_nhds
  filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
  have hy₀ := hf₀ y (ball_subset_ball (half_lt_self hr).le hy)
  have ha : ∀ z ∈ ball y φ.rOut, f z = f y := by
    intro z hz
    rw [hy₀]
    apply hf₀
    have hz' : dist z y < r/2 := lt_of_lt_of_le hz (min_le_right _ _)
    exact (dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hy])
  exact (ContDiffBump.normed_convolution_eq_right (μ := Measure.addHaar) ha).trans hy₀

end Extension

end FoldManifolds
