module
public import Solution.Composition.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for iterated Fréchet derivatives of the full reaction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K C b e : ℝ} {F : Scalar} {l k : ℕ} {x : E}

theorem ScalarBudget.mono {m : ℕ} (hf : ScalarBudget l b C F) (hm : m ≤ l) :
    ScalarBudget m b C F :=
  ⟨hf.1,fun _ hx => ⟨(hf.2 _ hx).1,fun j hj => (hf.2 _ hx).2 j (hj.trans hm)⟩⟩

def multiplyPart (hh : 1/2 < p.h) (hL : 0 < p.L) (T : E →L[ℝ] X) : X →L[ℝ] E →L[ℝ] X :=
  T.precomp X ∘L productCL hh hL

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem multiplyPart_norm {T : E →L[ℝ] X} (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    ‖multiplyPart hh hL T‖ ≤ productScale p := by
  apply ContinuousLinearMap.opNorm_le_bound _ (productScale_nonneg _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (productScale_nonneg _) (norm_nonneg _))
  exact fun x => (mulX_bound p hh hL u (T x)).trans
    (mul_le_mul_of_nonneg_left (hT x) (mul_nonneg (productScale_nonneg _) (norm_nonneg _)))

theorem multiplyPart_jet {T : E →L[ℝ] X} (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    {f : E → X} {M : ℝ} (hf : ContDiffAt ℝ k f x) (hm : ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    ContDiffAt ℝ k (multiplyPart hh hL T ∘ f) x ∧
    ‖iteratedFDeriv ℝ k (multiplyPart hh hL T ∘ f) x‖ ≤ productScale p*M := by
  refine ⟨(multiplyPart hh hL T).contDiff.contDiffAt.comp x hf,?_⟩
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hf le_rfl]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul (multiplyPart_norm hh hL hT) hm (norm_nonneg _) (productScale_nonneg _))

variable (ha : AlgebraBound p K) (hl : p.h ≤ l)
include ha hl

theorem composeX_smooth (hf : ScalarBudget (l+1+k) b C F) (hx : x ∈ fieldRegion K b e) :
    ContDiffAt ℝ k (composeX p F e) x ∧
    ‖iteratedFDeriv ℝ k (composeX p F e) x‖ ≤
      (2*productScale p)^k * compositionBound p b C l := by
  induction k generalizing x F with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,contDiffAt_zero]
    exact ⟨⟨_,(fieldRegion_open _ _ _).mem_nhds hx,
      (composeX_lipschitz hh hL ha hf hl e).continuousOn⟩,
      composeX_bound hh hL ha hf.restrict hl hx⟩
  | succ k ih =>
    let A := compositionD hh hL F e
    have hA (y : E) (hy : y ∈ fieldRegion K b e) :
        ContDiffAt ℝ k A y ∧ ‖iteratedFDeriv ℝ k A y‖ ≤
          (2*productScale p)^(k+1) * compositionBound p b C l := by
      obtain ⟨hu,bu⟩ := ih (hf.partial norm_eU) hy
      obtain ⟨hv,bv⟩ := ih (hf.partial norm_eV) hy
      obtain ⟨h₁,b₁⟩ := multiplyPart_jet hh hL (T := fastCL) (WithLp.norm_fst_le _) hu bu
      obtain ⟨h₂,b₂⟩ := multiplyPart_jet hh hL (T := slowCL) (WithLp.norm_snd_le _) hv bv
      refine ⟨h₁.add h₂,?_⟩
      have hr := (norm_add_le _ _).trans (add_le_add b₁ b₂)
      rw [← iteratedFDeriv_add_apply h₁ h₂] at hr
      exact hr.trans_eq (by ring)
    have hd (y : E) (hy : y ∈ fieldRegion K b e) :
        HasFDerivAt (composeX p F e) (A y) y :=
      (composition_lines hh hL ha (hf.mono (by omega)) hl e).hasFDerivAt
        ((fieldRegion_open _ _ _).mem_nhds hy) (hA y hy).1.continuousAt
    have he : fderiv ℝ (composeX p F e) =ᶠ[𝓝 x] A := by
      filter_upwards [(fieldRegion_open _ _ _).mem_nhds hx] with y hy using (hd y hy).fderiv
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt,← norm_iteratedFDeriv_fderiv,
      (he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact ⟨⟨A,⟨_,(fieldRegion_open _ _ _).mem_nhds hx,hd⟩,(hA x hx).1⟩,(hA x hx).2⟩

theorem composeX_hasFDerivAt (hf : ScalarBudget (l+2) b C F) (hx : x ∈ fieldRegion K b e) :
    HasFDerivAt (composeX p F e) (compositionD hh hL F e x) x := by
  have hc (d : BoxPoint) (hd : ‖d‖ = 1) :
      ContinuousAt (composeX p (partialScalar F d) e) x :=
    (composeX_lipschitz hh hL ha (hf.partial hd) hl e).continuousOn.continuousAt
      ((fieldRegion_open _ _ _).mem_nhds hx)
  apply (composition_lines hh hL ha hf.restrict hl e).hasFDerivAt
    ((fieldRegion_open _ _ _).mem_nhds hx)
  exact ((multiplyPart hh hL fastCL).continuous.continuousAt.comp (hc eU norm_eU)).add
    ((multiplyPart hh hL slowCL).continuous.continuousAt.comp (hc eV norm_eV))


end FoldManifolds

