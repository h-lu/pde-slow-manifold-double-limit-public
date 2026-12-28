module
public import Solution.Raw.Conclusion
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent vectors to the entire entrance level
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : V → ℝ} {f : V → E} {A : V →L[ℝ] E} {u v : V}
  {H : X → E} {J₀ : X →L[ℝ] E}

theorem submersion_curve (h : ContDiffAt ℝ 1 φ 0) (hu : fderiv ℝ φ 0 u = 1)
    (hv : fderiv ℝ φ 0 v = 0) :
    ∃ γ : ℝ → V, γ 0 = 0 ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, φ (γ t) = φ 0 := by
  let P := fun x : ℝ × ℝ => x.1 • v + x.2 • u
  let F := φ ∘ P
  have hd : ContDiffAt ℝ 1 F (0,0) :=
    (show ContDiffAt ℝ 1 φ (P (0,0)) by simpa [P] using h).comp _
      ((contDiffAt_fst.smul contDiffAt_const).add (contDiffAt_snd.smul contDiffAt_const))
  have hf := (h.differentiableAt one_ne_zero).hasFDerivAt
  have ha : (fderiv ℝ F (0,0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply real_map_invertible
    have hh := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0:ℝ) 0)).hasDerivAt
    have he : HasDerivAt (fun s : ℝ => φ (s • u)) 1 0 := by
      rw [← hu]
      exact (show HasFDerivAt φ (fderiv ℝ φ 0) ((0:ℝ) • u) by simpa using hf).comp_hasDerivAt
        0 (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u)
    have hh' : HasDerivAt (fun s : ℝ => φ (s • u))
        ((fderiv ℝ F (0,0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) 0 := by
      simpa only [F,P,Function.comp_def,zero_smul,zero_add] using! hh
    exact (hh'.unique he).trans_ne one_ne_zero
  let g := hd.implicitFunction one_ne_zero ha
  have hg : ContDiffAt ℝ 1 g 0 := hd.contDiffAt_implicitFunction one_ne_zero ha
  have he : g 0 = 0 := hd.implicitFunction_apply_self one_ne_zero ha
  let γ := fun t : ℝ => t • v + g t • u
  have hγ : γ 0 = 0 := by simp [γ,he]
  have eq : ∀ᶠ t in 𝓝 0, φ (γ t) = φ 0 := by
    filter_upwards [hd.eventually_apply_implicitFunction one_ne_zero ha] with t ht
    exact ht.trans (by simp [F,P])
  have hdγ : HasDerivAt γ (v + deriv g 0 • u) 0 := by
    have ht := (hg.differentiableAt one_ne_zero).hasDerivAt
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).add (ht.smul_const u)
  have hs := (show HasFDerivAt φ (fderiv ℝ φ 0) (γ 0) by rwa [hγ]).comp_hasDerivAt 0 hdγ
  have hz := hs.unique ((hasDerivAt_const 0 (φ 0)).congr_of_eventuallyEq eq)
  rw [map_add,hv,map_smul,hu,smul_eq_mul,mul_one,zero_add] at hz
  rw [hz,zero_smul,add_zero] at hdγ
  exact ⟨γ,hγ,hdγ,eq⟩

theorem submersion_reconstruction (h : ContDiffAt ℝ 1 f 0) (hf : HasFDerivAt f A 0)
    (hH : HasFDerivAt H J₀ (f 0).snd)
    (hu : bMeanCL (A u) = 1)
    (he : ∀ᶠ w in 𝓝 (0:V), bMean (f w) = bMean (f 0) → f w = H (f w).snd) :
    ∃ L : X →L[ℝ] E, ∀ v : V, A v = L (A v).snd := by
  have hk (v : V) (hv : bMeanCL (A v) = 0) : A v = J₀ (A v).snd := by
    have hd : ContDiffAt ℝ 1 (bMeanCL ∘ f) 0 := bMeanCL.contDiff.contDiffAt.comp _ h
    have hi := (bMeanCL.hasFDerivAt.comp 0 hf).fderiv
    obtain ⟨γ,hγ,hγ',hc⟩ := submersion_curve (u := u) (v := v) hd
      (by rw [hi]; exact hu) (by rw [hi]; exact hv)
    have hg := (show HasFDerivAt f A (γ 0) by rwa [hγ]).comp_hasDerivAt 0 hγ'
    have hs := slowCL.hasFDerivAt.comp_hasDerivAt 0 hg
    have hm : HasFDerivAt H J₀ ((slowCL ∘ f ∘ γ) 0) := by
      change HasFDerivAt H J₀ (f (γ 0)).snd
      rwa [hγ]
    apply hg.unique
    refine (hm.comp_hasDerivAt 0 hs).congr_of_eventuallyEq ?_
    filter_upwards [hc,hγ'.continuousAt.eventually (show ∀ᶠ w in 𝓝 (γ 0),
      bMean (f w) = bMean (f 0) → f w = H (f w).snd by rwa [hγ])] with t ht hh
    exact hh ht
  refine ⟨J₀ + (coeffCL 0).smulRight (A u-J₀ (A u).snd),fun v => ?_⟩
  let b := bMeanCL (A v)
  have hv : bMeanCL (A (v-b • u)) = 0 := by
    rw [map_sub,map_smul,map_sub,map_smul,hu,smul_eq_mul,mul_one]; exact sub_self b
  have hi := hk _ hv
  rw [map_sub,map_smul,WithLp.sub_snd,WithLp.smul_snd,map_sub,map_smul] at hi
  change A v = J₀ (A v).snd + b • (A u - J₀ (A u).snd)
  rw [smul_sub]
  exact (sub_eq_iff_eq_add.mp hi).trans (by abel)

end FoldManifolds
