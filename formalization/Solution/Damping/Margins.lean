module
public import Solution.Damping.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict margins for the perturbed scalar passage
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}

structure PassageSigns (p : Data) (d σ c : ℝ) : Prop where
  sections : Sections p
  size : max |ub p| p.ρ < d
  scale : d < p.d
  small : σ ∈ Ioo 0 (p.b/2)
  pos : 0 < c
  cont : ∀ a v, |a| ≤ d → |v| ≤ p.b → ContDiffAt ℝ ∞ p.R.f (a,v,0)
  left : ∀ v, |v| ≤ p.b → 2*c ≤ p.R.f (-d,v,0)
  early : ∀ v ∈ Icc σ p.b, p.R.f (0,v,0) ≤ -(2*c)
  late : ∀ a, |a| ≤ d → ∀ v ∈ Icc (-p.b) (-σ), 2*c ≤ p.R.f (a,v,0)
  right : ∀ a ∈ Icc (p.ρ/2) d, ∀ v ∈ Icc (-p.b) σ, 2*c ≤ p.R.f (a,v,0)

theorem SectionBox.signs (q : SectionBox p A V L B) (hr : Admissible p.R)
    (hd : max |ub p| p.ρ < d) (hd' : d < min A p.d) (hs : σ ∈ Ioo 0 (p.b/2))
    (hs' : σ < B (p.ρ/2)) :
    ∃ c, PassageSigns p d σ c := by
  have hρ := q.sections.2.1
  have hb := q.sections.1
  have hρd := (le_max_right _ _).trans_lt hd
  have hd₀ := hρ.trans hρd
  have hdA := (lt_min_iff.mp hd').1
  have hi : Icc (-p.b) p.b ⊆ Icc (-V) V := Icc_subset_Icc (neg_le_neg q.vertical.le) q.vertical.le
  have hA : Icc (-d) d ⊆ Icc (-A) A := Icc_subset_Icc (neg_le_neg hdA.le) hdA.le
  have h₀ : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith,q.apos.le⟩
  have hleft : -d ∈ Icc (-A) A := hA ⟨le_rfl,by linarith⟩
  have hl : p.b < B (-d) := by
    have hu := (abs_lt.mp ((le_max_left _ _).trans_lt hd)).1
    rw [← q.scalar.left_root]
    exact q.scalar.strict_left hr hleft hu q.sections.negative
  have hv : σ < p.b := by linarith [hs.2]
  have hv' : -p.b < σ := by linarith [hs.1]
  have hc (x : ℝ × ℝ) (hx : x.1 ∈ Icc (-A) A) (hy : x.2 ∈ Icc (-p.b) p.b) :
      ContinuousAt (fun w : ℝ × ℝ => p.R.f (w.1,w.2,0)) x :=
    ((q.original (abs_le.mpr hx) (abs_le.mpr (hi hy))).1.continuousAt.comp (f :=
      fun w : ℝ × ℝ => (w.1,w.2,(0:ℝ))) (by fun_prop))
  obtain ⟨c₁,h₁,m₁⟩ := compact_positive (isCompact_Icc (a := -p.b) (b := p.b))
    (f := fun v => p.R.f (-d,v,0))
    (fun v hv => (hasDerivAt_fast_v (q.original (abs_le.mpr hleft)
      (abs_le.mpr (hi hv))).1).continuousAt.continuousWithinAt)
    (fun v hv => q.scalar.below hleft (hi hv) (hv.2.trans_lt hl))
  have hI : Icc σ p.b ⊆ Icc (-p.b) p.b := Icc_subset_Icc_left hv'.le
  obtain ⟨c₂,h₂,m₂⟩ := compact_positive (isCompact_Icc (a := σ) (b := p.b))
    (f := fun v => -p.R.f (0,v,0))
    (fun v hv => (hasDerivAt_fast_v (q.original (abs_le.mpr h₀)
      (abs_le.mpr (hi (hI hv)))).1).neg.continuousAt.continuousWithinAt)
    (fun v hv => neg_pos.mpr (q.scalar.above h₀ (hi (hI hv)) (by
      rw [(q.scalar.bottom hr).1]; exact hs.1.trans_le hv.1)))
  have hJ : Icc (-p.b) (-σ) ⊆ Icc (-p.b) p.b :=
    Icc_subset_Icc_right (by linarith [hs.1])
  obtain ⟨c₃,h₃,m₃⟩ := compact_positive
    ((isCompact_Icc (a := -d) (b := d)).prod (isCompact_Icc (a := -p.b) (b := -σ)))
    (f := fun w : ℝ × ℝ => p.R.f (w.1,w.2,0))
    (fun x hx => (hc x (hA hx.1) (hJ hx.2)).continuousWithinAt)
    (fun _ hx => q.scalar.below (hA hx.1) (hi (hJ hx.2))
      ((hx.2.2.trans_lt (neg_lt_zero.mpr hs.1)).trans_le (q.scalar.nonneg hr (hA hx.1))))
  have hK : Icc (-p.b) σ ⊆ Icc (-p.b) p.b := Icc_subset_Icc_right hv.le
  have hR : Icc (p.ρ/2) d ⊆ Icc (-A) A := (Icc_subset_Icc_left (by linarith)).trans hA
  obtain ⟨c₄,h₄,m₄⟩ := compact_positive
    ((isCompact_Icc (a := p.ρ/2) (b := d)).prod (isCompact_Icc (a := -p.b) (b := σ)))
    (f := fun w : ℝ × ℝ => p.R.f (w.1,w.2,0))
    (fun x hx => (hc x (hR hx.1) (hK hx.2)).continuousWithinAt)
    (fun x hx => q.scalar.below (hR hx.1) (hi (hK hx.2)) (hx.2.2.trans_lt (hs'.trans_le (by
      rcases hx.1.1.eq_or_lt with h|h
      · rw [h]
      · exact (q.scalar.strict_right hr (hR hx.1) (by linarith) h).le))))
  let c := min (min c₁ c₂) (min c₃ c₄) / 2
  have hmin : 2*c ≤ min (min c₁ c₂) (min c₃ c₄) := by unfold c; linarith
  obtain ⟨h₁',h₂'⟩ := le_min_iff.mp (le_min_iff.mp hmin).1
  obtain ⟨h₃',h₄'⟩ := le_min_iff.mp (le_min_iff.mp hmin).2
  exact ⟨c,q.sections,hd,(lt_min_iff.mp hd').2,hs,by unfold c; positivity,
    fun _ _ ha hv => (q.original (ha.trans hdA.le) (hv.trans q.vertical.le)).1,
    fun v hv => h₁'.trans (m₁ v (abs_le.mp hv)),
    fun v hv => by linarith [m₂ v hv],
    fun a ha v hv => h₃'.trans (m₃ (a,v) ⟨abs_le.mp ha,hv⟩),
    fun a ha v hv => h₄'.trans (m₄ (a,v) ⟨ha,hv⟩)⟩


theorem SectionBox.passage_signs (q : SectionBox p A V L B) (hr : Admissible p.R) :
    ∃ d σ c, d < A ∧ PassageSigns p d σ c := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min q.upper q.sections.2.2.1)
  have hρ := q.sections.2.1
  have hρ' : p.ρ < A := (le_max_right _ _).trans_lt q.upper
  have hh := q.scalar.right_pos hr (a := p.ρ/2) ⟨by linarith,by linarith⟩ (by linarith)
  obtain ⟨σ,hs,hs'⟩ := exists_between (lt_min (half_pos q.sections.1) hh)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
  obtain ⟨c,hc⟩ := q.signs hr hd hd' ⟨hs,h₁⟩ h₂
  exact ⟨d,σ,c,(lt_min_iff.mp hd').1,hc⟩


end FoldManifolds
