module
public import Solution.Dynamics.Values
public import Solution.Window.CutLipschitz
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth dependence of each finite cut reaction coefficient
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {F : Scalar} {e : ℝ}

theorem basis_smooth (p : Data) (j : ℕ) : ContDiff ℝ ∞ (basis p j) := by
  change ContDiff ℝ ∞ (fun s => basis p j s)
  by_cases hj : j = 0
  · subst j
    simpa using (contDiff_const (𝕜 := ℝ) (E := ℝ) (c := (1:ℝ)) (n := ∞))
  simp only [basis,ite_eq_right hj]
  exact contDiff_const.mul (((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const _).cos)

theorem cut_component_smooth (hχ : Cutoff p.χ) (j : ℕ) :
    ContDiff ℝ ∞ (fun x => cut p x j) := by
  simp_rw [cut_apply p hχ]
  have hd := (projectionCL (j+1)).contDiff (n := ∞)
  exact (coeffCL j).contDiff.mul (hχ.1.comp ((hd.norm_sq ℝ).div_const _))

def cutField (p : Data) (n : ℕ) (u : X) := field p (P n (cut p u))

theorem cutField_smooth (hχ : Cutoff p.χ) (hn : 0 < n) :
    ContDiff ℝ ∞ (Function.uncurry (cutField p n)) := by
  change ContDiff ℝ ∞ (fun x : X × ℝ => cutField p n x.1 x.2)
  simp only [cutField,field_P p _ hn,coeff]
  exact ContDiff.sum fun j _ => (contDiff_const.mul
    ((cut_component_smooth hχ j).comp contDiff_fst)).mul
    ((basis_smooth p j).comp contDiff_snd)

def rowValues (p : Data) (n : ℕ) (e : ℝ) (x : ℝ × E) (s : ℝ) :=
  (cutField p n x.2.fst s, clock p e x.1 + cutField p n x.2.snd s, e)

theorem rowValues_smooth (hχ : Cutoff p.χ) (hn : 0 < n) (e : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (rowValues p n e)) := by
  have hc := cutField_smooth hχ hn
  have h₁ : ContDiff ℝ ∞ (fun z : (ℝ × E) × ℝ => z.1.2) := contDiff_snd.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun z : (ℝ × E) × ℝ => clock p e z.1.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp contDiff_fst))
  exact (hc.comp ((fastCL.contDiff.comp h₁).prodMk contDiff_snd)).prodMk
    ((ht.add (hc.comp ((slowCL.contDiff.comp h₁).prodMk contDiff_snd))).prodMk contDiff_const)

theorem rowValues_eq (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ)
    (x : ℝ × E) (hr : retained n x.2) (s : ℝ) :
    rowValues p n e x s = values p e (cutPoint p e x.1 x.2) s := by
  simp only [rowValues,cutField,← cut_P p hχ,hr.1,hr.2,values,cutPoint,pt_snd,pt_fst,
    field_add p hh hL,field_flat]

def cutMode (p : Data) (n : ℕ) (F : Scalar) (e : ℝ) (j : ℕ) (x : ℝ × E) :=
  (q p j)^(p.h/2) * (integralX p (fun s => F (rowValues p n e x s)*basis p j s) / p.L)

theorem cutMode_eq (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ)
    (x : ℝ × E) (hr : retained n x.2) (j : ℕ) :
    cutMode p n F e j x = mode p F e (cutPoint p e x.1 x.2) j := by
  simp_rw [cutMode,rowValues_eq hh hL hχ x hr]
  rfl

theorem smooth_integral_at {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {x : X'} {g : X' → ℝ → ℝ} (hL : 0 < p.L)
    (hg : ∀ s ∈ spatial p, ContDiffAt ℝ 1 (Function.uncurry g) (x,s)) :
    ContDiffAt ℝ 1 (fun z => integralX p (g z)) x := by
  let V := {y | ContDiffAt ℝ 1 (Function.uncurry g) y}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hy =>
    ContDiffAt.eventually hy (by simp)
  have hsub : ({x} : Set X') ×ˢ spatial p ⊆ V := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    change y = x at hy
    exact hy.symm ▸ hg s hs
  obtain ⟨U₀,U₁,ho',_,hx,hs,hV⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact (spatial p) from isCompact_Icc) ho hsub
  have hc : ContDiffOn ℝ 1 (Function.uncurry g) (U₀ ×ˢ spatial p) :=
    fun _ hy => (show ContDiffAt ℝ 1 (Function.uncurry g) _ from
      hV (show _ ∈ U₀ ×ˢ U₁ from ⟨hy.1,hs hy.2⟩)).contDiffWithinAt
  have h := ContDiffOn.parametric_integral (𝕜 := ℝ) (n := 1) (μ := volume)
    (f := g) ho' isCompact_Icc Ioc_subset_Icc_self hc measure_Ioc_lt_top.ne
  simp only [integralX,intervalIntegral.integral_of_le (spatial_le p hL)]
  exact h.contDiffAt (ho'.mem_nhds (hx (mem_singleton _)))

theorem cutMode_smooth (hL : 0 < p.L) (hχ : Cutoff p.χ) (hn : 0 < n)
    {x : ℝ × E} (hF : ∀ s ∈ spatial p, ContDiffAt ℝ ∞ F (rowValues p n e x s)) (j : ℕ) :
    ContDiffAt ℝ 1 (cutMode p n F e j) x := by
  have hf : ∀ s ∈ spatial p, ContDiffAt ℝ 1
      (Function.uncurry (fun z s => F (rowValues p n e z s)*basis p j s)) (x,s) := by
    intro s hs
    have h := (hF s hs).comp (x,s) (f := Function.uncurry (rowValues p n e))
      (rowValues_smooth hχ hn e).contDiffAt
    exact (h.mul ((basis_smooth p j).comp contDiff_snd).contDiffAt).of_le (by simp)
  exact contDiffAt_const.mul ((smooth_integral_at hL hf).div_const _)


end FoldManifolds
