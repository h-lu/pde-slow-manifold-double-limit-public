module
public import Solution.Fold.Negative
public import Solution.Fold.ImplicitJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform separation of the scalar roots from the vertical faces
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem compact_floor {T : Type} [TopologicalSpace T] {S : Set T} {u : T → ℝ}
    (hs : IsCompact S) (hn : S.Nonempty) (hc : ContinuousOn u S) (hp : ∀ x ∈ S, 0 < u x) :
    ∃ m > 0, ∀ x ∈ S, m ≤ u x := by
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hn hc
  exact ⟨u x,hp x hx,fun _ hz => hm hz⟩

variable {p : Data} {K : ℝ}
namespace FrozenPlan

variable (d : FrozenPlan p K) {n : ℕ} {x : D} {a v : ℝ} {z : W} {w : X}

theorem scalar : ScalarSections p d.A d.V d.b := by
  refine ⟨d.tests.sections,d.upper,d.vertical,fun a ha => ?_⟩
  have hi := d.tests.box a (abs_le.mp
    ((abs_le.mpr ha).trans (d.aroom.trans d.hA).le))
  refine ⟨d.range a ha,hi.2.1,hi.2.2.1,fun v hv => ?_⟩
  have hj := hi.2.2.2 v (abs_le.mp ((abs_le.mpr hv).trans (d.vroom.trans d.hV).le))
  exact ⟨hj.1,hj.2.2.2.1,fun he => (hasDerivAt_fast_v hj.1).deriv.symm.trans_lt
    (hj.2.2.2.2 (.inl he))⟩

theorem above (ha : a ∈ Icc (-d.A) d.A) (hv : v ∈ Icc (-d.V) d.V)
    (hb : d.b a < v) : p.R.f (a,v,0) < 0 := by
  have he := (d.scalar.graph a ha).2.2.2
  have hi := abs_le.mp (d.range a ha).le
  exact negative_to_right (f := fun v => p.R.f (a,v,0))
    (fun x hx => (hasDerivAt_fast_v (he x hx).1).continuousAt.continuousWithinAt)
    (fun x hx hz => ⟨_,(he x hx).2.2 ((he x hx).2.1.mp hz),hasDerivAt_fast_v (he x hx).1⟩)
    hi ((he _ hi).2.1.mpr rfl) hv hb

theorem root_margin :
    ∃ m > 0, ∀ a ∈ Icc (-d.A) d.A, m ≤ p.R.f (a,-d.V,0) ∧
      p.R.f (a,d.V,0) ≤ -m ∧ ∀ v ∈ Icc (-d.V) d.V,
        m ≤ max |p.R.f (a,v,0)| (-fv p.R (a,v,0)) := by
  let U := Icc (-d.A) d.A
  let V := Icc (-d.V) d.V
  let T := U ×ˢ V
  have hn := nonempty_Icc.mpr (neg_le_self d.apos.le)
  have hn' := nonempty_Icc.mpr (neg_le_self d.vpos.le)
  have hl : -d.V ∈ V := left_mem_Icc.mpr (neg_le_self d.vpos.le)
  have hr : d.V ∈ V := right_mem_Icc.mpr (neg_le_self d.vpos.le)
  have hf (a) (ha : a ∈ U) (v) (hv : v ∈ V) := (d.scalar.graph a ha).2.2.2 v hv
  have hc (v) (hv : v ∈ V) : ContinuousOn (fun a => p.R.f (a,v,0)) U :=
    fun a ha => (hasDerivAt_fast_u (hf a ha v hv).1).continuousAt.continuousWithinAt
  obtain ⟨r,hr₀,hr₁⟩ := compact_floor isCompact_Icc hn ((hc _ hl).inf (hc _ hr).neg)
    (fun a ha => lt_min (d.scalar.below ha hl (abs_lt.mp (d.range _ ha)).1)
      (neg_pos.mpr (d.above ha hr (abs_lt.mp (d.range _ ha)).2)))
  let q := fun x : ℝ × ℝ => (x.1,x.2,(0:ℝ))
  let g := fun x => max |p.R.f (q x)| (-fv p.R (q x))
  have hg : ContinuousOn g T := by
    intro x hx
    have hd := (hf _ hx.1 _ hx.2).1
    have hq : ContinuousAt q x := by unfold q; fun_prop
    exact ((hd.continuousAt.comp (f := q) hq).abs.sup
      (((smooth_dFast hd).continuousAt.comp (f := q) hq).clm_apply (continuousAt_const (y := eV))).neg).continuousWithinAt
  obtain ⟨m,hm,hm'⟩ := compact_floor (isCompact_Icc.prod isCompact_Icc) (hn.prod hn') hg
    (fun x hx => by
      have h := hf _ hx.1 _ hx.2
      by_cases hz : p.R.f (q x) = 0
      · exact (neg_pos.mpr (h.2.2 (h.2.1.mp hz))).trans_le (le_max_right _ _)
      · exact (abs_pos.mpr hz).trans_le (le_max_left _ _))
  refine ⟨min r m,lt_min hr₀ hm,fun a ha => ?_⟩
  have he := le_min_iff.mp (hr₁ a ha)
  exact ⟨(min_le_left _ _).trans he.1,le_neg.mpr ((min_le_left _ _).trans he.2),
    fun v hv => (min_le_right _ _).trans (hm' (a,v) ⟨ha,hv⟩)⟩

end FrozenPlan

end FoldManifolds
