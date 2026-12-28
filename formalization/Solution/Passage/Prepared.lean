module
public import Solution.Transport.Anchor
public import Solution.Scalar.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prepared scalar input at arbitrary fixed sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V e : ℝ}

structure ScalarSections (p : Data) (A V : ℝ) (B : ℝ → ℝ) : Prop where
  sections : Sections p
  upper : max |ub p| p.ρ < A
  vertical : p.b < V
  graph : ∀ a ∈ Icc (-A) A, |B a| < V ∧ ContDiffAt ℝ 2 B a ∧
    0 < iteratedDeriv 2 B a ∧ ∀ v ∈ Icc (-V) V,
      ContDiffAt ℝ ∞ p.R.f (a,v,0) ∧ (p.R.f (a,v,0) = 0 ↔ v = B a) ∧
      (v = B a → fv p.R (a,v,0) < 0)

theorem Sections.scalar (hs : Sections p) : ∃ A V B, ScalarSections p A V B := by
  obtain ⟨A,hA,V,hV,_,_,_,B,h⟩ := hs.2.2.2.2.2.2.2
  refine ⟨A,V,B,hs,hA,hV,fun a ha => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h a ha
  refine ⟨h₁,h₂,h₃,fun v hv => ?_⟩
  obtain ⟨h₅,_,_,h₆,h₇⟩ := h₄ v hv
  exact ⟨h₅,h₆,fun he => (hasDerivAt_fast_v h₅).deriv.symm.trans_lt (h₇ (.inl he))⟩

theorem Sections.base (hs : Sections p) :
    ub p ∈ rootWindow p ∧ p.R.f (ub p,p.b,0) = 0 :=
  Classical.epsilon_spec hs.2.2.2.1.exists

theorem Sections.negative (hs : Sections p) : ub p < 0 :=
  hs.base.1.2.trans (by have := Real.sqrt_pos.mpr hs.1; linarith)

def baseSlope (p : Data) := qb p / pb p

theorem Sections.slope (hs : Sections p) : 0 < baseSlope p :=
  div_pos_of_neg_of_neg hs.2.2.2.2.2.1 hs.2.2.2.2.1

variable {B : ℝ → ℝ}

theorem ScalarSections.prepared (h : ScalarSections p A V B) :
    ∃ D > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), (∃! u, entryRoot p e u) ∧ |ai p e - ub p| ≤ D*e := by
  have hs := h.sections
  have hv : p.b ∈ Icc (-V) V := abs_le.mp (by rw [abs_of_pos hs.1]; exact h.vertical.le)
  have ha := (le_max_left _ _).trans_lt h.upper
  have hf := ((h.graph _ (abs_le.mp ha.le)).2.2.2 _ hv).1
  let F := fun x : ℝ × ℝ => p.R.f (x.2,p.b,x.1) - x.1 * baseSlope p
  have hc : ContDiffAt ℝ ∞ F (0,ub p) :=
    (hf.comp (0,ub p) (f := fun x : ℝ × ℝ => (x.2,p.b,x.1)) (by fun_prop)).sub (by fun_prop)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ F (0,ub p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    have h₁ := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt (ub p) (f := fun t => (0,t))
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h₂ : fderiv ℝ F (0,ub p) (0,1) = pb p := by
      have he : HasDerivAt (fun t => F (0,t)) (pb p) (ub p) := by
        simpa only [F,pb,(hasDerivAt_fast_u hf).deriv,zero_mul,sub_zero] using hasDerivAt_fast_u hf
      exact h₁.unique he
    exact real_map_invertible _ (show fderiv ℝ F (0,ub p) (0,1) ≠ 0 from
      (h₂.trans_lt hs.2.2.2.2.1).ne)
  let g := hc.implicitFunction hn hi
  have hg : ContDiffAt ℝ ∞ g 0 := hc.contDiffAt_implicitFunction hn hi
  have he : g 0 = ub p := hc.implicitFunction_apply_self hn hi
  have hu : ∀ᶠ t in 𝓝 0, F (t,g t) = F (0,ub p) := hc.eventually_apply_implicitFunction hn hi
  have hw : ∀ᶠ t in 𝓝 0, g t ∈ rootWindow p :=
    hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (he.symm ▸ hs.base.1 : g 0 ∈ rootWindow p))
  obtain ⟨K,U,hU,hL⟩ := (hg.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hs.2.2.2.2.2.2.1,self_mem_nhdsWithin,(hu.and hw).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds hU] with t ht ht' hu' htU
  have hi' : entryRoot p t (g t) := by
    refine ⟨hu'.2,?_⟩
    simpa only [F,hs.base.2,zero_mul,sub_zero,sub_eq_zero,baseSlope,mul_div_assoc] using hu'.1
  have he' : ai p t = g t := ht.unique (Classical.epsilon_spec ht.exists) hi'
  refine ⟨ht,?_⟩
  have hb := hL.dist_le_mul _ htU 0 (mem_of_mem_nhds hU)
  rw [Real.dist_eq,Real.dist_eq,he,sub_zero,abs_of_pos (show 0 < t from ht')] at hb
  rw [he']
  linarith [show 0 < t from ht']


end FoldManifolds

