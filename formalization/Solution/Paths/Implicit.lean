module
public import Solution.Comparison.Family
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth parameter dependence via a contractive iterate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

variable [CompleteSpace V] [CompleteSpace B] {x : V} {u : V → B} {T : V → B → B}

theorem invertible_contraction {f : B → B} {y : B} (hc : ContractingWith (1/2) f) :
    (1 - fderiv ℝ f y).IsInvertible := by
  have ht : ‖fderiv ℝ f y‖ < 1 := (norm_fderiv_le_of_lipschitz ℝ hc.2).trans_lt (by norm_num)
  exact ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub (fderiv ℝ f y) ht),rfl⟩

theorem fixed_contDiffAt (hf : ContDiffAt ℝ 1 (Function.uncurry T) (x,u x))
    (hu : ∀ᶠ z in 𝓝 x, T z (u z) = u z)
    (hc : ∀ᶠ z in 𝓝 x, ContractingWith (1/2) (T z)) :
    ContDiffAt ℝ 1 u x := by
  let F := fun z : V × B => z.2 - T z.1 z.2
  have hF : ContDiffAt ℝ 1 F (x,u x) := contDiffAt_snd.sub hf
  have hd : fderiv ℝ F (x,u x) ∘L ContinuousLinearMap.inr ℝ V B =
      1 - fderiv ℝ (T x) (u x) := by
    have hι : HasFDerivAt (fun y : B => (x,y)) (ContinuousLinearMap.inr ℝ V B) (u x) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have ha := (hF.differentiableAt one_ne_zero).hasFDerivAt.comp (u x) hι
    have ht : DifferentiableAt ℝ (T x) (u x) :=
      (hf.differentiableAt one_ne_zero).comp _ hι.differentiableAt
    exact ha.unique ((hasFDerivAt_id _).sub ht.hasFDerivAt)
  have hi : (fderiv ℝ F (x,u x) ∘L ContinuousLinearMap.inr ℝ V B).IsInvertible :=
    hd.symm ▸ invertible_contraction hc.self_of_nhds
  let v := hF.implicitFunction one_ne_zero hi
  have hv : ContDiffAt ℝ 1 v x := hF.contDiffAt_implicitFunction one_ne_zero hi
  have he : ∀ᶠ z in 𝓝 x, F (z,v z) = F (x,u x) :=
    hF.eventually_apply_implicitFunction one_ne_zero hi
  apply hv.congr_of_eventuallyEq
  filter_upwards [he,hu,hc] with z hz hz' hc'
  simp only [F,hu.self_of_nhds,sub_self,sub_eq_zero] at hz
  exact (hc'.fixedPoint_unique hz').trans (hc'.fixedPoint_unique hz.symm).symm

theorem iterate_contDiffAt (hf : ContDiffAt ℝ 1 (Function.uncurry T) (x,u x))
    (hu : ∀ᶠ z in 𝓝 x, T z (u z) = u z)
    (m : ℕ) (hc : ∀ᶠ z in 𝓝 x, ContractingWith (1/2) ((T z)^[m])) :
    ContDiffAt ℝ 1 u x := by
  have h₀ : Function.IsFixedPt (T x) (u x) := hu.self_of_nhds
  have hi (k : ℕ) : ContDiffAt ℝ 1 (fun z : V × B => (T z.1)^[k] z.2) (x,u x) := by
    induction k with
    | zero => exact contDiffAt_snd
    | succ k ih =>
      have h₁ : ContDiffAt ℝ 1 (Function.uncurry T) (x,(T x)^[k] (u x)) := by
        rw [show (T x)^[k] (u x) = u x from h₀.iterate k]; exact hf
      simp only [Function.iterate_succ_apply']
      exact h₁.comp (x,u x) (contDiffAt_fst.prodMk ih)
  apply fixed_contDiffAt (T := fun z => (T z)^[m]) (hi m) _ hc
  exact hu.mono fun z hz => Function.IsFixedPt.iterate (f := T z) (x := u z) hz m

end FoldManifolds
