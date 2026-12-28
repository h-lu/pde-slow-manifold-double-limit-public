module
public import Solution.Frozen.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact phase derivative on the homogeneous section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V Y Z L M A' V' a v : ℝ} {b θ : ℝ → ℝ} {R : Reaction}
  {x : D} {w : Phase} {y : Phase × D} {n k : ℕ}

theorem splitModes_flat (n : ℕ) (a : ℝ) : splitModes n (flat a) = (a,0) := by
  change (flat a 0,P n (Q (flat a))) = _
  simp [Q]

theorem splitModes_split (n : ℕ) (a : ℝ) (v : X) :
    splitModes n (flat a + Q v) = (a,P n (Q v)) := by
  have hq : Q (Q v) = Q v := by rw [Q,P_one]; simp [Q_apply]
  rw [map_add,splitModes_flat]
  change (a,0) + (Q v 0,P n (Q (Q v))) = _
  rw [hq]; simp [Q_apply]

theorem input_flat (θ : ℝ → ℝ) (a v c : ℝ) :
    frozenInput θ ((a,0),par c (flat v)) = pt (flat (θ a)) (flat v) := by
  simp [frozenInput,Q]

theorem input_derivative (hs : ContDiff ℝ ∞ θ) (y : Phase × D) (w : Phase) :
    HasFDerivAt (frozenInput θ) (fderiv ℝ (frozenInput θ) y) y ∧
    fderiv ℝ (frozenInput θ) y (w,0) =
      pt (flat (deriv θ y.1.1 * w.1) + Q w.2) 0 := by
  have ha := (hs.differentiable (by simp) (histMeanCL y)).hasDerivAt.hasFDerivAt
  have hb := flatLI.toContinuousLinearMap.hasFDerivAt.comp y
    (ha.comp y histMeanCL.hasFDerivAt)
  have hd := (ptFast.hasFDerivAt.comp y (hb.add histFastCL.hasFDerivAt)).add
    (ptSlow.hasFDerivAt.comp y histSlowCL.hasFDerivAt)
  rw [input_formula,hd.fderiv]
  refine ⟨hd,?_⟩
  change pt (flat (w.1 * deriv θ y.1.1) + Q w.2) 0 + pt 0 0 = _
  rw [pt_add,add_zero,add_zero,mul_comm]

theorem frozenForce_flat (hh : 1/2 < p.h) (hL : 0 < p.L)
    (R : Reaction) (θ : ℝ → ℝ) (n : ℕ) (a v c : ℝ) :
    frozenForce p R θ n ((a,0),par c (flat v)) = (R.f (θ a,v,0),0) := by
  simp only [frozenForce,Function.comp_apply,input_flat,composeX_flat hh hL,splitModes_flat]

def phasePartial (F : Phase × D → Phase) (y : Phase × D) : Phase →L[ℝ] Phase :=
  (fderiv ℝ F y).comp (ContinuousLinearMap.inl ℝ Phase D)

theorem phasePartial_flat (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hf : ContDiff ℝ ∞ R.f) (hs : ContDiff ℝ ∞ θ)
    (n : ℕ) (a v c : ℝ) (w : Phase) :
    phasePartial (frozenForce p R θ n) ((a,0),par c (flat v)) w =
      partialScalar R.f eU (θ a,v,0) • (deriv θ a * w.1,P n (Q w.2)) := by
  let y := ((a,(0:X)),par c (flat v))
  obtain ⟨hi,hd⟩ := input_derivative hs y w
  have hf' := (composeX_global hh hL ha hf 0 (frozenInput θ y)).2
  have he := (splitModes n).hasFDerivAt.comp y (hf'.comp y hi)
  change fderiv ℝ (frozenForce p R θ n) y (w,0) = _
  rw [frozenForce,he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hd]
  unfold y
  rw [input_flat,compositionD_flat hh hL,pt_snd,smul_zero,add_zero,pt_fst,map_smul,splitModes_split]

end FoldManifolds

