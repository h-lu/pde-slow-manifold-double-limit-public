module
public import Solution.Relaxation.Root
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation of the projected reaction in the small parameter
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

def eThird : BoxPoint := (0,0,1)

theorem eThird_unit : ‖eThird‖ = 1 := by simp [eThird,Prod.norm_mk]

theorem parameter_mode_derivative (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hf : ScalarBudget (l+1) b C F) (hl : p.h ≤ l)
    (hw : w ∈ fieldRegion K b e) (he : |e| < b) (j : ℕ) :
    HasDerivAt (fun r => composeX p F r w j) (composeX p (partialScalar F eThird) e w j) e := by
  let A := {r : ℝ | |r| < b}
  have hA : A ∈ 𝓝 e := continuous_abs.continuousAt (gt_mem_nhds he)
  let m := volume.restrict (Ioc (-p.L/2) (p.L/2))
  let f := fun r s => atField p F r w s * basis p j s
  let d := fun r s => atField p (partialScalar F eThird) r w s * basis p j s
  have h₀ (r : ℝ) (hr : r ∈ A) : FieldBox K b r w :=
    ⟨hw.1.le,hw.2.1.le,le_of_lt hr⟩
  have hc (r : ℝ) (hr : r ∈ A) : Continuous (f r) :=
    ((h₀ _ hr).continuous ha hh hL hf).fun_mul (continuous_basis p j)
  have hd := hf.partial eThird_unit
  have hd' : Continuous (d e) :=
    ((h₀ _ he).continuous ha hh hL hd).fun_mul (continuous_basis p j)
  have hi : Integrable (f e) m := ((hc e he).intervalIntegrable _ _).1
  have ht (s r) (hr : r ∈ A) : HasDerivAt (fun a => f a s) (d r s) r :=
    (((hf.2 _ ((h₀ _ hr).mem ha s)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r (field p w.fst s)).prodMk
        ((hasDerivAt_const r (field p w.snd s)).prodMk (hasDerivAt_id' r)))).mul_const _
  have hi' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C*2) (F := f) (F' := d) hA
    (show ∀ᶠ r in 𝓝 e, AEStronglyMeasurable (f r) m from by
      filter_upwards [hA] with r hr using (hc r hr).aestronglyMeasurable)
    hi hd'.aestronglyMeasurable (Eventually.of_forall (fun s r hr => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hd.value ((h₀ _ hr).mem ha s)) (abs_basis_le p j s)
        (abs_nonneg _) hd.1)) (integrableOn_const (by simp)) (Eventually.of_forall ht)
  rw [composeX,pack_apply ((h₀ _ he).mode_bound hh hL ha hd hl le_rfl).1,
    mode,intervalIntegral.integral_of_le (spatial_le p hL)]
  refine ((hi'.2.div_const p.L).const_mul ((q p j)^(p.h/2))).congr_of_eventuallyEq ?_
  filter_upwards [hA] with r hr
  rw [composeX,pack_apply ((h₀ _ hr).mode_bound hh hL ha hf.restrict hl le_rfl).1,
    mode,intervalIntegral.integral_of_le (spatial_le p hL)]

theorem ForceJets.base_strict (h : ForceJets p l K b C M) : p.b < b := by
  have hi := h.entry
  exact lt_of_le_of_lt (le_mul_of_one_le_left hi.le h.alg.1)
    ((mul_lt_mul_of_pos_left (by linarith [h.scale] : p.b < 2*p.b+2*p.d)
      (zero_lt_one.trans_le h.alg.1)).trans h.margin)

theorem ForceJets.parameter_bound (h : ForceJets p l K b C M)
    (hf : ScalarBudget (l+1) b C F) (hw : w ∈ fieldRegion K b 0)
    (he : e ∈ Icc 0 p.b) :
    ‖composeX p F e w-composeX p F 0 w‖ ≤ compositionBound p b C l*e := by
  have hx (t) (ht : t ∈ Icc (0:ℝ) 1) : |t*e| < b := by
    rw [abs_of_nonneg (mul_nonneg ht.1 he.1)]
    exact ((mul_le_of_le_one_left he.1 ht.2).trans he.2).trans_lt h.base_strict
  have hy (t) (ht : t ∈ Icc (0:ℝ) 1) : w ∈ fieldRegion K b (t*e) :=
    ⟨hw.1,hw.2.1,(hx _ ht).le⟩
  have hi := coord_deriv_norm (f := fun t => composeX p F (t*e) w)
    (g := fun t => e • composeX p (partialScalar F eThird) (t*e) w)
    (B := compositionBound p b C l*e) (fun t ht j => by
      have hd := (parameter_mode_derivative h.order h.length h.alg hf h.jets
        (hy t ht) (hx t ht) j).comp t ((hasDerivAt_id' t).mul_const e)
      simpa only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_one,mul_comm,
        Function.comp_def] using! hd)
    (fun t ht => by
      rw [norm_smul,Real.norm_of_nonneg he.1,mul_comm]
      exact mul_le_mul_of_nonneg_right (composeX_bound h.order h.length h.alg
        (hf.partial eThird_unit) h.jets (hy _ ht)) he.1)
  simpa using hi


end FoldManifolds
