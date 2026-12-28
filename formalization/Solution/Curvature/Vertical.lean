module
public import Solution.Curvature.Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar second differences along the decaying wave
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

def verticalSecond (F : Scalar) := partialScalar (partialScalar F eV) eV

theorem verticalSecond_eq (hf : ContDiffAt ℝ ∞ F (a,v,0)) :
    iteratedDeriv 2 (fun z => F (a,z,0)) v = verticalSecond F (a,v,0) := by
  have h₁ : HasDerivAt (fun z => partialScalar F eV (a,z,0)) (verticalSecond F (a,v,0)) v :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := eV))
      |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v (f := fun z => (a,z,0))
      ((hasDerivAt_const v a).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v (0:ℝ))))
  rw [iteratedDeriv_succ,iteratedDeriv_one,← h₁.deriv]
  apply EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun z : ℝ => (a,z,(0:ℝ))) v := by fun_prop
  filter_upwards [hc.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))] with z hz
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    (f := fun t => (a,t,0)) ((hasDerivAt_const z a).prodMk
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z (0:ℝ))))).deriv

theorem vertical_deriv (hf : ContDiffAt ℝ ∞ F (a,v+t*d,0)) :
    HasDerivAt (fun s => F (a,v+s*d,0)) (d*partialScalar F eV (a,v+t*d,0)) t := by
  have hi : HasDerivAt (fun s => (a,v+s*d,(0:ℝ))) (d • eV) t := by
    simpa [eV,Prod.smul_mk] using! (hasDerivAt_const t a).prodMk
      ((((hasDerivAt_id' t).mul_const d).const_add v).prodMk (hasDerivAt_const t (0:ℝ)))
  simpa only [map_smul,smul_eq_mul] using!
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hi

def secondGap (x y z : ℝ) := (x-y)-(y-z)

theorem secondGap_mvt {f g k : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (1/2) 1, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (1/2) 1, HasDerivAt g (k s) s) :
    ∃ t ∈ Icc (1/2) 1, secondGap (f 1) (f (3/4)) (f (1/2)) = k t/16 := by
  have hd (s) (hs : s ∈ Icc (1/2:ℝ) (3/4)) :
      HasDerivAt (fun z => f (z+1/4)-f z) (g (s+1/4)-g s) s := by
    have hx := hf (s+1/4) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact (hx.comp_add_const _ _).fun_sub (hf s ⟨hs.1,by linarith [hs.2]⟩)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ (by norm_num : (1/2:ℝ) < 3/4)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hi : s < s+1/4 := by linarith
  have hj (t) (ht : t ∈ Icc s (s+1/4)) : t ∈ Icc (1/2:ℝ) 1 :=
    ⟨hs.1.le.trans ht.1,by linarith [ht.2,hs.2]⟩
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope g k hi
    (fun t ht => (hg t (hj _ ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (hj _ (Ioo_subset_Icc_self ht)))
  refine ⟨t,hj t (Ioo_subset_Icc_self ht),?_⟩
  rw [show 3/4+1/4 = (1:ℝ) by norm_num,show 1/2+1/4 = (3/4:ℝ) by norm_num,
    show 3/4-1/2 = (1/4:ℝ) by norm_num] at he
  rw [add_sub_cancel_left] at ht'
  unfold secondGap
  linarith only [he,ht']

theorem vertical_gap (hf : ∀ t ∈ Icc (1/2) 1, ContDiffAt ℝ ∞ F (a,v+t*d,0)) :
    ∃ t ∈ Icc (1/2) 1, secondGap (F (a,v+1*d,0)) (F (a,v+(3/4)*d,0)) (F (a,v+(1/2)*d,0)) =
      d^2*verticalSecond F (a,v+t*d,0)/16 := by
  refine secondGap_mvt (fun s hs => vertical_deriv (hf _ hs)) (fun s hs => ?_)
  have h : ContDiffAt ℝ ∞ (partialScalar F eV) (a,v+s*d,0) :=
    ((hf _ hs).fderiv_right (by simp)).clm_apply contDiffAt_const
  rw [pow_two,mul_assoc]
  exact (vertical_deriv h).const_mul d

end FoldManifolds
