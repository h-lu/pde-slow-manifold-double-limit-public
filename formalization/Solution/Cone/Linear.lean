module
public import Solution.Cone.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar-coefficient approximation to the linearized fast operator in all observation orders
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

def scalarD (F : Scalar) (a v e : ℝ) (x : E) :=
  partialScalar F eU (a,v,e) • x.fst + partialScalar F eV (a,v,e) • x.snd

def slopeCost (p : Data) (l : ℕ) (b C : ℝ) := partialCost p l b C + C

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h
theorem linear_pos : 0 < slopeCost p l b C :=
  add_pos_of_nonneg_of_pos (partialCost_nn _ _ _ _) h.budget.2.1

theorem around_flat (hf : ScalarBudget (l+2) b C F) (hw : w ∈ fieldRegion K b e)
    (hv : flatPair a v ∈ fieldRegion K b e) (hr : ‖w-flatPair a v‖ ≤ r)
    (hs : s ∈ Icc (-p.h) p.h) (z : E) :
    ‖lower p s (compositionD h.order h.length F e w z - scalarD F a v e z)‖ ≤
      partialCost p l b C*r*(‖lower p s z.fst‖+‖lower p s z.snd‖) := by
  have hi := compositionD_variation h.order h.length hs w (flatPair a v) z e F
  have hg (d : BoxPoint) (hd : ‖d‖ = 1) :=
    mul_le_mul_of_nonneg_left ((h.strong_lip (hf.partial hd) hw hv).trans
      (mul_le_mul_of_nonneg_left hr (compositionLip_nonneg _ _ _ _))) (productScale_nonneg p)
  rw [flatPair,compositionD_flat] at hi
  refine hi.trans ?_
  rw [partialCost,mul_assoc (productScale _) (compositionLip _ _ _ _) r,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hg _ norm_eU) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hg _ norm_eV) (norm_nonneg _))

theorem scalar_time (hf : ScalarBudget (l+2) b C F) (he : |e| ≤ p.b)
    (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) (hs : s ≤ p.h) (z : E) :
    ‖lower p s (scalarD F a v e z-scalarD F a v 0 z)‖ ≤
      C*|e| *(‖lower p s z.fst‖+‖lower p s z.snd‖) := by
  rw [scalarD,scalarD,add_sub_add_comm,← sub_smul,← sub_smul,lower_add _ hs,
    lower_smul hs,lower_smul hs,mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (h.scalar_parameter (hf.partial norm_eU) he ha hv)
    (norm_nonneg _)) (mul_le_mul_of_nonneg_right (h.scalar_parameter (hf.partial norm_eV) he ha hv)
      (norm_nonneg _))

theorem linear_local (hf : ScalarBudget (l+2) b C F) (hw : w ∈ fieldRegion K b e)
    (he : |e| ≤ p.b) (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) (he' : |e| ≤ r)
    (hr : ‖w-flatPair a v‖ ≤ r) (hs : s ∈ Icc (-p.h) p.h) (z : E) :
    ‖lower p s (compositionD h.order h.length F e w z - scalarD F a v 0 z)‖ ≤
      slopeCost p l b C*r*(‖lower p s z.fst‖+‖lower p s z.snd‖) := by
  have hi := h.around_flat hf hw (h.flat_region he ha hv) hr hs z
  have hj := h.scalar_time hf he ha hv hs.2 z
  rw [lower_sub p hs.2] at hi hj ⊢
  rw [slopeCost,add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hi
    (hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' h.budget.2.1.le)
      (by positivity))))

theorem fast_linear (hw : w ∈ fieldRegion K b e)
    (he : |e| ≤ p.b) (ha : |a| ≤ p.d) (hv : |v| ≤ 2*p.b) (he' : |e| ≤ r)
    (hr : ‖w-flatPair a v‖ ≤ r) (z : E) :
    ‖projectedD h n p.R.f e w z-P n (fu p.R (a,v,0) • z.fst + fv p.R (a,v,0) • z.snd)‖ ≤
      slopeCost p l b C*r*(‖z.fst‖+‖z.snd‖) := by
  have hi := h.linear_local h.extra.scalar.1 hw he ha hv he' hr
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩ z
  simp only [lower_self] at hi
  rw [projectedD,ContinuousLinearMap.comp_apply,projectionCL_apply,← P_sub]
  exact (norm_P_le _ _).trans hi

end ForceJets

end FoldManifolds
