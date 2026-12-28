module
public import Solution.Capture.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transverse forcing and its cancellative zero coefficient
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
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}

namespace PreparedModel
variable (q : PreparedModel p)

def residualField (n : ℕ) (e : ℝ) (w : E) :=
  composeX p p.R.f e w-composeX p p.R.f 0 (q.block.foot n w)

def correction (n : ℕ) (e : ℝ) (Y : Path) (s : ℝ) :=
  par (meanSpeed p n e Y s - q.block.speed n (footCL (Y s))) (slowVelocity p n e e Y s)

def transverseInput (n : ℕ) (e : ℝ) (Y : Path) (s : ℝ) :=
  Q (P n (q.residualField n e (Y s))) -
    fderiv ℝ (q.block.G n) (footCL (Y s)) (q.correction n e Y s)

end PreparedModel

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u) (m₀ : CaptureRoom q a r)
include h m₀

theorem graph_remainder (hs : s ∈ Icc 0 u) :
    ‖q.residualField n e (Y s)-fu p.R (aMean (Y s),bMean (Y s),0) • q.block.gap n (Y s)‖ ≤
      compositionBound p q.b q.C q.l*e + q.remainderRate r * ‖q.block.gap n (Y s)‖ := by
  obtain ⟨_,ha,hv,_⟩ := h.means _ hs
  have hw := q.domain.flat_region (by simpa using q.domain.entry.le : |(0:ℝ)| ≤ p.b)
    ha (hv.trans (by linarith [q.domain.entry]))

  have ht := (wave_bound (q.block.foot n (Y s))).trans (h.graph_wave m₀ hs)
  rw [q.block.foot_mean n (h.label_mem m₀ hs),show bMean (q.block.foot n (Y s)) = bMean (Y s)
    by rw [bMean,q.block.foot_snd]; rfl] at ht
  have hx := q.domain.erase_e (h.region _ hs)
  have hi := q.domain.linearize_pair hw hx (h.graph_region m₀ hs)
    (((wave_bound _).trans (h.amplitude _ hs)).trans (le_mul_of_one_le_left m₀.radius.1.le
      (by linarith [q.graph_nn]))) ht (s := p.h) ⟨by linarith [q.domain.order],le_rfl⟩
  rw [lower_self,lower_self,lower_self,q.block.foot_snd,sub_self,norm_zero,mul_zero,add_zero,
    q.block.gap_eq] at hi
  have hb := q.domain.parameter_bound q.domain.budget.scalar.1 hx ⟨h.rate.le,h.small_e⟩
  unfold PreparedModel.residualField
  rw [show composeX p p.R.f e (Y s)-composeX p p.R.f 0 (q.block.foot n (Y s)) =
    (composeX p p.R.f e (Y s)-composeX p p.R.f 0 (Y s))+
    (composeX p p.R.f 0 (Y s)-composeX p p.R.f 0 (q.block.foot n (Y s))) by abel,
    add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hb hi)

theorem graph_zero (hs : s ∈ Icc (3*a/e) u) :
    |meanSpeed p n e Y s-q.block.speed n (footCL (Y s))| ≤
      compositionBound p q.b q.C q.l*e + q.remainderRate r * ‖q.block.gap n (Y s)‖ := by
  have hi := Icc_subset_Icc_left h.positive_start.le hs
  have hh := (coord_le _ 0).trans (h.graph_remainder m₀ hi)
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,q.block.gap_centered n
    (h.label_mem m₀ hi),smul_zero,sub_zero] at hh
  rw [h.actual_mean hs,h.speed_graph m₀ hi]
  exact hh

theorem graph_source (hs : s ∈ Icc 0 u) :
    ‖Q (P n (q.residualField n e (Y s)))‖ ≤ compositionBound p q.b q.C q.l*e +
      q.remainderRate r*‖q.block.gap n (Y s)‖+q.block.L*‖q.block.gap n (Y s)‖ := by
  obtain ⟨ha,_,hv,_⟩ := h.means _ hs
  have hh := q.block.tests.slope ha (hv.trans q.block.tests.vertical.le)
  exact (norm_Q_le _).trans ((norm_P_le _ _).trans ((norm_le_norm_sub_add _ _).trans
    (add_le_add (h.graph_remainder m₀ hs) (by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)))))

theorem transverse_bound (hs : s ∈ Icc (3*a/e) u) :
    ‖q.transverseInput n e Y s‖ ≤ μ p 1/2*‖q.block.gap n (Y s)‖+q.loadCost*e := by
  have hi := Icc_subset_Icc_left h.positive_start.le hs
  have hh := (norm_par_le _ _).trans (add_le_add (h.graph_zero m₀ hs)
    (h.slow_bound m₀ (Icc_subset_Icc_left h.slow_age hs)))
  have hb := (q.block.graph_jets n).derivative.norm_le (h.label_mem m₀ hi)
  have hd := (ContinuousLinearMap.le_opNorm _ (q.correction n e Y s)).trans
    (mul_le_mul hb hh (norm_nonneg _) q.graph_nn)
  apply (norm_sub_le _ _).trans
  refine (add_le_add (h.graph_source m₀ hi) hd).trans ?_
  have ht := mul_le_mul_of_nonneg_right m₀.margin (norm_nonneg (q.block.gap n (Y s)))
  unfold PreparedModel.loadCost
  linarith only [ht]

end Flight

end FoldManifolds

