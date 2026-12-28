module
public import Solution.Frozen.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mean saturation and the full field input to the fast reaction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V Y Z L M A' V' a v : ℝ} {b θ : ℝ → ℝ} {R : Reaction}
  {x : D} {w : Phase} {y : Phase × D} {n k : ℕ}

def histMeanCL : Phase × D →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ Phase D)

def histFastCL : Phase × D →L[ℝ] X :=
  removeCL.comp ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ Phase D))

def histSlowCL : Phase × D →L[ℝ] X :=
  labelCL.comp (ContinuousLinearMap.snd ℝ Phase D)

def frozenInput (θ : ℝ → ℝ) (y : Phase × D) :=
  pt (flat (θ y.1.1) + Q y.1.2) y.2.snd

theorem input_formula (θ : ℝ → ℝ) :
    frozenInput θ = (ptFast ∘ (flatLI.toContinuousLinearMap ∘ (θ ∘ histMeanCL) + ⇑histFastCL))
      + (ptSlow ∘ histSlowCL) := by
  funext y
  change _ = pt (flat (θ y.1.1)+Q y.1.2) 0 + pt 0 y.2.snd
  rw [pt_add,add_zero,zero_add]; rfl

theorem input_jets (hs : Saturation A A' θ) (hv : 0 ≤ V) (k : ℕ) :
    ∃ M, JetBounds (fullSlab 1 V 1) k M (frozenInput θ) := by
  obtain ⟨N,hN⟩ := hs.jets k
  have h₁ := (hN.precomp histMeanCL (S := fullSlab 1 V 1) (fun _ _ => mem_univ _)).map
    flatLI.toContinuousLinearMap
  have h₂ := JetBounds.clm (k := k) (S := fullSlab 1 V 1) histFastCL zero_le_one
    (fun y hy => (norm_Q_le y.1.2).trans hy.1)
  have h₃ := JetBounds.clm (k := k) (S := fullSlab 1 V 1) histSlowCL
    (add_nonneg hv zero_le_one) (fun _ hy => slowPatch_size hy.2)
  rw [input_formula]
  exact ⟨_,((h₁.add h₂).map ptFast).add (h₃.map ptSlow)⟩

theorem input_range (hs : Saturation A A' θ) (hv : 0 ≤ V) (hK : 1 ≤ K) :
    ∃ b > 0, MapsTo (frozenInput θ) (fullSlab 1 V 1) (fieldRegion K b 0) := by
  have hk := zero_lt_one.trans_le hK
  have ha := (abs_nonneg _).trans (hs.size 0)
  refine ⟨K*(A'+V+1)+1,by positivity,fun y hy => ?_⟩
  have h₁ : ‖(frozenInput θ y).fst‖ ≤ A'+V+1 := by
    refine (norm_add_le (flat (θ y.1.1)) (Q y.1.2)).trans ?_
    rw [norm_flat]
    exact add_le_add ((hs.size _).trans (le_add_of_nonneg_right hv)) ((norm_Q_le _).trans hy.1)
  have h₂ : ‖(frozenInput θ y).snd‖ ≤ A'+V+1 :=
    (slowPatch_size hy.2).trans (by linarith)
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ hk.le],
    by linarith [mul_le_mul_of_nonneg_left h₂ hk.le],by rw [abs_zero]; positivity⟩

def splitModes (n : ℕ) : X →L[ℝ] Phase :=
  (coeffCL 0).prod ((projectionCL n).comp removeCL)

theorem splitModes_bound (n : ℕ) : ‖splitModes n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul,Prod.norm_def]
  exact max_le (coord_le w 0) ((norm_P_le n (Q w)).trans (norm_Q_le w))

def frozenForce (p : Data) (R : Reaction) (θ : ℝ → ℝ) (n : ℕ) : Phase × D → Phase :=
  splitModes n ∘ (composeX p R.f 0 ∘ frozenInput θ)

theorem frozenForce_jets (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hf : ContDiff ℝ ∞ R.f) (hs : Saturation A A' θ) (hv : 0 ≤ V) :
    ∃ M ≥ 0, ∀ n, JetBounds (fullSlab 1 V 1) 4 M (frozenForce p R θ n) := by
  obtain ⟨C,hC⟩ := input_jets hs hv 4
  obtain ⟨b,hb,ht⟩ := input_range hs hv ha.1
  obtain ⟨M,hM⟩ := composeX_global_bounds hh hL ha hf hb 0 4
  have hd := hM.comp hC ht
  exact ⟨_,hd.nn,fun n => (hd.map (splitModes n)).mono le_rfl
    (mul_le_of_le_one_left hd.nn (splitModes_bound n))⟩

end FoldManifolds
