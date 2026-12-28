module
public import Solution.Attraction.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform attracting tube and a choice of the two terminal slow times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}

structure AttractionBand (p : Data) (d σ c a L δ N : ℝ) : Prop extends PassageSigns p d σ c where
  stable : 0 < a
  shift : 10*a ≤ L
  radius : 0 < δ
  vertical : ∀ x ∈ Icc (-d) 0, ∀ v ∈ Icc σ p.b, |fv p.R (x,v,0)| ≤ N
  slope : ∀ x ∈ Icc (-d) 0, ∀ v ∈ Icc σ p.b, |p.R.f (x,v,0)| ≤ δ →
    fu p.R (x,v,0) ∈ Icc (-L) (-(10*a))

namespace SectionBox
variable (q : SectionBox p A V L B)
include q

theorem attraction_band (h : PassageSigns p d σ c) (hd : d ≤ A) (ha : 0 < a) (hl : 10*a ≤ L)
    (hr : ∀ x ∈ Icc (-d) 0, σ ≤ B x → fu p.R (x,B x,0) < -(10*a)) :
    ∃ δ N, AttractionBand p d σ c a L δ N := by
  let U := Icc (-d) (0:ℝ) ×ˢ Icc σ p.b
  let J := fun x : ℝ × ℝ => (x.1,x.2,(0:ℝ))
  have hx (x) (hi : x ∈ U) : |x.1| ≤ A :=
    (abs_le.mpr ⟨hi.1.1,hi.1.2.trans h.width.le⟩).trans hd
  have hv (x) (hi : x ∈ U) : |x.2| ≤ V :=
    (abs_le.mpr ⟨by linarith [h.small.1,hi.2.1,q.sections.1],hi.2.2⟩).trans q.vertical.le
  have hf (x) (hi : x ∈ U) := (q.original (hx x hi) (hv x hi)).1
  have hj (x) : ContinuousAt J x := by unfold J; fun_prop
  have hd' (x) (hi : x ∈ U) :=
    ((hf x hi).continuousAt_fderiv (by simp)).comp (f := J) (hj x)
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (show ContinuousOn (fun x => fv p.R (J x)) U from fun x hi =>
      ((hd' _ hi).clm_apply (continuousAt_const (y := eV))).continuousWithinAt)
  let g := fun x => max |p.R.f (J x)| (-(10*a)-fu p.R (J x))
  have hc : ContinuousOn g U := fun x hi =>
    (((hf _ hi).continuousAt.comp (f := J) (hj x)).abs.sup
      (continuousAt_const.sub ((hd' _ hi).clm_apply (continuousAt_const (y := eU))))).continuousWithinAt
  obtain ⟨m,hm,hm'⟩ := compact_positive (isCompact_Icc.prod isCompact_Icc) hc (fun x hi => by
    by_cases hz : p.R.f (J x) = 0
    · have he := ((q.scalar.graph _ (abs_le.mp (hx x hi))).2.2.2 _ (abs_le.mp (hv x hi))).2.1.mp hz
      apply lt_of_lt_of_le _ (le_max_right _ _)
      dsimp only [J]
      rw [he]
      exact sub_pos.mpr (hr _ hi.1 (hi.2.1.trans he.le))
    · exact (abs_pos.mpr hz).trans_le (le_max_left _ _))
  refine ⟨m/2,N,h,ha,hl,half_pos hm,fun x hi v ht => ?_,fun x hi v ht hs => ?_⟩
  · simpa only [Real.norm_eq_abs,J] using hN (x,v) ⟨hi,ht⟩
  have hi' : (x,v) ∈ U := ⟨hi,ht⟩
  refine ⟨(abs_lt.mp (q.slope (hx _ hi') (hv _ hi'))).1.le,?_⟩
  have hh := hm' (x,v) hi'
  dsimp only [g,J] at hh
  rcases le_max_iff.mp hh with h'|h' <;> linarith

theorem bands (hr : Admissible p.R) (hD : 0 ≤ D₀) :
    ∃ d σ c a δ N, d < A ∧ 3*D₀*σ < a*p.b/8 ∧ AttractionBand p d σ c a L δ N := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min q.upper q.sections.2.2.1)
  have hA := (lt_min_iff.mp hd').1
  have hb := q.sections.1
  have hρ := q.sections.2.1
  have hh : p.ρ < A := (le_max_right _ _).trans_lt q.upper
  have h₀ := q.scalar.right_pos hr (a := p.ρ/2) ⟨by linarith,by linarith⟩ (by linarith)
  let D₁ := (1+24*D₀)/p.b
  have hp : 0 < D₁ := by unfold D₁; positivity
  have hr' := q.scalar.rate hr (show 0 < 10*D₁ by positivity)
    (hρ.trans ((le_max_right _ _).trans_lt hd)) hA
  obtain ⟨σ,hσ,h₁⟩ := (hr'.and (show ∀ᶠ σ in 𝓝[>] (0:ℝ),
    σ ∈ Ioo 0 (min (p.b/2) (min (B (p.ρ/2)) (L/(10*D₁)))) from
      Ioo_mem_nhdsGT (lt_min (half_pos hb) (lt_min h₀
        (div_pos q.rate (by positivity)))))).exists
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁.2
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  have h₆ := (lt_div_iff₀ (by positivity : 0 < 10*D₁)).mp h₅
  obtain ⟨c,hc⟩ := q.signs hr hd hd' ⟨h₁.1,h₂⟩ h₄
  obtain ⟨δ,N,hN⟩ := q.attraction_band hc hA.le (mul_pos hp h₁.1) (by linarith) (fun x hx hu => by
    rw [← mul_assoc]
    exact hσ x hx hu)
  refine ⟨d,σ,c,D₁*σ,δ,N,hA,?_,hN⟩
  have he : D₁*p.b = 1+24*D₀ := div_mul_cancel₀ _ hb.ne'
  linarith only [congrArg (· * σ) he,h₁.1]

end SectionBox

end FoldManifolds
