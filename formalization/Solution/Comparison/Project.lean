module
public import Solution.Assembly.Prefix
public import Solution.LinearFlow.Starter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection and subtraction of the mixed Green equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

theorem restrictPair_of_retained {x : E} (h : retained n x) : restrictPair n x = x :=
  pt_ext h.1 h.2

theorem Mixed.formula (hy : Mixed p n e τ j a Z Y) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (hτ : τ ∈ stepInterval p e) (hz : ContinuousOn Z (stepInterval p e)) :
    ∃ F : Path, Continuous F ∧ EqOn (tilting p e τ j Y) (mixedInverse p e τ j a F)
      (stepInterval p e) ∧ ∀ t ∈ stepInterval p e,
        F t = tilt p e τ j t • (cutForce p n e t (Z t + Y t) - cutForce p n e t (Z t)) := by
  obtain ⟨y,hw⟩ := hy.weighted
  have hs := hτ.1.trans hτ.2
  have hc := h.stepForcing_continuous he hs n τ j hz y
  have hf := hy.to_fixed hτ hw hc
  refine ⟨_,hc,fun t ht => ?_,fun t ht => hw.forcing hs n Z ht⟩
  exact (hw ⟨t,ht⟩).symm.trans ((congrArg (fun v : StepPath p e => v ⟨t,ht⟩) hf).symm.trans
    (mixMap_eval _ _ hc _))

theorem P_response {f : ℝ → X} {x : ℝ} (n k : ℕ) :
    (if keeps n k then response x τ 0 (fun r => f r k) t else 0) =
      response x τ 0 (fun r => P n (f r) k) t := by
  by_cases hk : keeps n k
  · simp only [P_apply,ite_eq_left hk]
  simp [P_apply,hk,response]

theorem restrictPair_mixed (hj : keeps n j) (hc : Continuous F) (ht : t ∈ stepInterval p e)
    (τ x : ℝ) :
    restrictPair n (mixedInverse p e τ j x F t) =
      mixedInverse p e τ j x (restrictPair n ∘ F) t := by
  have hf := (restrictPair n).continuous.comp hc
  apply pt_ext <;> refine eq_of_coords fun k => ?_
  · rw [restrictPair_apply,pt_fst,P_apply,mixedInverse,mixedInverse,
      linearMixed_fast _ _ _ _ _ ht hc,linearMixed_fast _ _ _ _ _ ht hf]
    exact P_response (f := fastCL ∘ F) n k
  · rw [restrictPair_apply,pt_snd,P_apply,mixedInverse,mixedInverse,
      linearMixed_slow _ _ _ _ _ ht hc,linearMixed_slow _ _ _ _ _ ht hf]
    by_cases he : k = j
    · subst k
      simp only [ite_eq_left hj,Function.comp_apply,restrictPair_apply,
        pt_snd,P_apply]
    · simp only [ite_eq_right he]
      exact P_response (f := slowCL ∘ F) n k

def sharedStep (p : Data) (n : ℕ) (e τ i : ℝ) (j : ℕ) (Y Y' : Path) : Path :=
  fun t => obs p i (tilt p e τ j t • (Y t - restrictPair n (Y' t)))

theorem Mixed.compare_formula (hy : Mixed p n e τ j a Z Y) (hy' : Mixed p m e τ j a Z' Y')
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hτ : τ ∈ stepInterval p e)
    (hz : ContinuousOn Z (stepInterval p e)) (hz' : ContinuousOn Z' (stepInterval p e))
    (hn : Subrank n m) (hj : keeps n j) (hi : i ≤ p.h) :
    ∃ F : Path, Continuous F ∧ EqOn (sharedStep p n e τ i j Y Y')
      (mixedInverse p e τ j 0 F) (stepInterval p e) ∧ ∀ t ∈ stepInterval p e,
      F t = obs p i (tilt p e τ j t •
        ((cutForce p n e t (Z t + Y t) - cutForce p n e t (Z t)) -
        (cutForce p n e t (Z' t + Y' t) - cutForce p n e t (Z' t)))) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hy.formula h he hτ hz
  obtain ⟨G,hG,h₃,h₄⟩ := hy'.formula h he hτ hz'
  have hh := (restrictPair n).continuous.comp hG
  refine ⟨_,(obs_continuous hi).comp (hF.sub hh),fun t ht => ?_,fun t ht => ?_⟩
  · unfold sharedStep
    rw [smul_sub,← map_smul]
    change obs p i (tilting p e τ j Y t - restrictPair n (tilting p e τ j Y' t)) = _
    rw [h₁ ht,h₃ ht,restrictPair_mixed hj hG ht,obs_mixed_sub hi ht hF hh,sub_self,mul_zero]
  · simp only [Function.comp_apply,Pi.sub_apply,h₂ _ ht,h₄ _ ht,map_smul,map_sub,
      hn.cutForce,smul_sub]

end FoldManifolds
