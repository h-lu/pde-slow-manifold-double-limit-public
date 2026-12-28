module
public import Solution.Waves.Single
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The curvature information at the prescribed elliptic root
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {P P' v₀ v₁ : BoxPoint} {f₀ : Scalar}

def entryPoint (p : Data) : BoxPoint := (ub p,p.b,0)
def fieldVector (a b : ℝ) : BoxPoint := (a,b,0)
def second (f : Scalar) (P v₀ v₁ : BoxPoint) := fderiv ℝ (fderiv ℝ f) P v₀ v₁
def hessianValue (f : Scalar) (P : BoxPoint) (a b c d : ℝ) :=
  second f P (fieldVector a b) (fieldVector c d)

theorem fieldVector_eq (a b : ℝ) : fieldVector a b = a • eU + b • eV := by
  simp [fieldVector,eU,eV]

theorem second_partial (hf : ContDiffAt ℝ ∞ f₀ P) (v₀ v₁ : BoxPoint) :
    partialScalar (partialScalar f₀ v₁) v₀ P = second f₀ P v₀ v₁ := by
  let Q := ContinuousLinearMap.apply ℝ ℝ v₁
  have he := Q.hasFDerivAt.comp P
    (((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  change fderiv ℝ (Q ∘ fderiv ℝ f₀) P v₀ = _
  rw [he.fderiv]; rfl

theorem hessian_expand (hf : ContDiffAt ℝ ∞ f₀ P) (a b c d : ℝ) :
    hessianValue f₀ P a b c d = second f₀ P eU eU * a*c +
      second f₀ P eU eV*(a*d+b*c) + second f₀ P eV eV*b*d := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  simp only [hessianValue,second,fieldVector_eq,map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,hsym eV eU]
  ring

namespace ScalarSections
variable {A₀ V₀ : ℝ} (q : ScalarSections p A₀ V₀ A)
include q

theorem tangent_at (ha : |a| < A₀) :
    dFast p.R (a,A a,0) (1,deriv A a,0) = 0 := by
  obtain ⟨hv,hd,_,hs⟩ := q.graph _ (abs_le.mp ha.le)
  have hf := (hs _ (abs_le.mp hv.le)).1
  apply ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
    (f := fun x => (x,A x,(0:ℝ))) ((hasDerivAt_id a).prodMk
      ((hd.differentiableAt (by norm_num)).hasDerivAt.prodMk (hasDerivAt_const a 0)))).unique
  refine (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ha)] with x hx
  have hh := q.graph x (Ioo_subset_Icc_self hx)
  exact (hh.2.2.2 _ (abs_le.mp hh.1.le)).2.1.mpr rfl

theorem curvature_at (ha : |a| < A₀) :
    hessianValue p.R.f (a,A a,0) 1 (deriv A a) 1 (deriv A a) +
      iteratedDeriv 2 A a * fv p.R (a,A a,0) = 0 := by
  let X := fun x => (x,A x,(0:ℝ))
  let Y := fun x => ((1:ℝ),deriv A x,(0:ℝ))
  obtain ⟨hv,hg,_,hs⟩ := q.graph _ (abs_le.mp ha.le)
  have hf := (hs _ (abs_le.mp hv.le)).1
  have h₁ := (hg.differentiableAt (by norm_num)).hasDerivAt
  have h₂ := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hc := ((smooth_dFast hf).differentiableAt (by simp)).hasFDerivAt
  have ht : HasDerivAt Y (0,deriv (deriv A) a,0) a :=
    (hasDerivAt_const a 1).prodMk (h₂.prodMk (hasDerivAt_const a 0))
  have hd := (hc.comp_hasDerivAt a (f := X)
    ((hasDerivAt_id a).prodMk (h₁.prodMk (hasDerivAt_const a 0)))).clm_apply ht
  have hh : HasDerivAt (fun x => dFast p.R (X x) (Y x)) 0 a := by
    refine (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ha)] with u hu
    exact q.tangent_at (abs_lt.mpr hu)
  have he := hd.unique hh
  rw [show (0,deriv (deriv A) a,(0:ℝ)) = deriv (deriv A) a • eV by simp [eV],
    map_smul,smul_eq_mul] at he
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using! he

end ScalarSections

theorem Sections.entry_smooth (hs : Sections p) : ContDiffAt ℝ ∞ p.R.f (entryPoint p) := by
  obtain ⟨_,_,_,_,h⟩ := hs.sectionBox
  exact (h.original ((le_max_left _ _).trans h.upper.le)
    (by rw [abs_of_pos hs.1]; exact h.vertical.le : |p.b| ≤ _)).1

theorem Sections.entry_hessian (hs : Sections p) :
    second p.R.f (entryPoint p) eV eV ≠ 0 ∨ second p.R.f (entryPoint p) eU eV ≠ 0 ∨
      second p.R.f (entryPoint p) eU eU ≠ 0 := by
  obtain ⟨_,_,_,_,q⟩ := hs.sectionBox
  have ha := (le_max_left _ _).trans_lt q.upper
  have h := q.scalar.curvature_at ha
  rw [q.scalar.left_root,← show entryPoint p = (ub p,p.b,0) from rfl,hessian_expand hs.entry_smooth] at h
  have hd := (q.box _ (abs_le.mp ha.le)).2.2.1
  have hv : fv p.R (entryPoint p) < 0 := by
    exact (hasDerivAt_fast_v (a := ub p) (v := p.b) (e := 0) hs.entry_smooth).deriv.symm.trans_lt
      hs.2.2.2.2.2.1
  by_contra! h₀
  simp only [h₀.1,h₀.2.1,h₀.2.2,zero_mul,zero_add] at h
  exact (mul_neg_of_pos_of_neg hd hv).ne h

end FoldManifolds
