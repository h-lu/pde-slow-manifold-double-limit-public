module
public import Solution.Prefix.Tail
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isolation of the negative entrance root from the frozen graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {d : Bounds} {k : Critical} {w : W}
  {a u : ℝ} {f : X}

theorem par_fixed_continuous (w : W) : Continuous (fun a => par a w) := by
  simpa only [Pi.add_def,parTime_apply,par_add,add_zero,zero_add] using
    (parTime.continuous.add (continuous_const (y := par 0 w)))

theorem FrozenGraph.strictConvex (h : FrozenGraph p n d k) (hw : w ∈ ballN n d.Z) :
    StrictConvexOn ℝ (Ioo (-d.A) d.A) (fun a => k.B (par a w)) := by
  have hs := (h.2.2.2.2.2.2.2.1 w hw).2.2
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
  · intro a ha
    exact (((hs a (abs_lt.mpr ha)).1.1.continuousAt).comp (f := fun t => par t w)
      (par_fixed_continuous w).continuousAt).continuousWithinAt
  · intro a ha
    have hh := h.1.trans_le (hs a (abs_lt.mpr ha)).2.2.1
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,Function.iterate_succ,Function.iterate_zero,
      Function.comp_apply,id_eq] using! hh

theorem FrozenGraph.left_unique (h : FrozenGraph p n d k) (hw : w ∈ ballN n d.Z)
    (ha : |a| < d.A) (hu : |u| < d.A) (hal : a < k.af w) (hul : u < k.af w)
    (he : k.B (par a w) = k.B (par u w)) : a = u := by
  have gc := (h.strictConvex hw).convexOn
  have hf := h.2.2.2.2.2.2.2.1 w hw
  have hz : k.af w ∈ Ioo (-d.A) d.A := abs_lt.mp hf.1
  rcases lt_trichotomy a u with h'|h'|h'
  · exact False.elim ((gc.lt_left_of_right_lt (abs_lt.mp ha) hz
      (Ioo_subset_openSegment ⟨h',hul⟩) ((hf.2.2 _ hu).2.2.2.1 hul.ne)).ne he.symm)
  · exact h'
  · exact False.elim ((gc.lt_left_of_right_lt (abs_lt.mp hu) hz
      (Ioo_subset_openSegment ⟨h',hal⟩) ((hf.2.2 _ ha).2.2.2.1 hal.ne)).ne he)

theorem elliptic_mean (he : Elliptic p n (surface k a f) f) : F p k a f = 0 := by
  have h₀ : keeps n 0 := by unfold keeps pde; omega
  have h := he.2.2.2 0
  rw [μ_zero,zero_mul,force,ite_eq_left h₀] at h
  exact h.symm

theorem FrozenGraph.negative_root (h : FrozenGraph p n d k) (hb : 0 < p.b)
    (hw : w ∈ ballN n (2*p.r)) :
    let z := aMinus k (atBase p w)
    |z| < d.A ∧ z < k.af w ∧ p.b = k.B (par z w) := by
  obtain ⟨hc,_,_,_,_,hv,hr,hg,hf,hu,_,hi⟩ := h
  have hw' : w ∈ ballN n d.Z := ⟨hw.1,hw.2.trans hr⟩
  obtain ⟨hi,hpos,_⟩ := hi _ hw
  obtain ⟨ha,he,_⟩ := hu _ (retained_atBase hw p) hi
  refine ⟨ha,?_,((((hg w hw').2.2 _ ha).2.2.2.2 p.b
    (by rwa [abs_of_pos hb])).2.2.2.2.2.2.1).mp (elliptic_mean he)⟩
  have hs := Real.sqrt_pos_of_pos hpos
  have ht := (hf _ hw' _ ⟨hs.le,Real.sqrt_lt_sqrt hpos.le hi.2.2.2⟩).1.1
  unfold aMinus
  rw [show tail (atBase p w) = w from tail_vOf _ _]
  exact sub_lt_self _ (mul_pos hs (hc.trans_le ht))



/-- A radius independent of the rank suffices for all trial equilibria. -/
def EntranceGap (p : Data) (d : Bounds) (η : ℝ) :=
  |ub p| + η ≤ d.A ∧ ub p + η + d.C*(2*p.r)^2 ≤ 0

theorem FrozenGraph.isolated (h : FrozenGraph p n d k) (hb : 0 < p.b)
    {η : ℝ} (hη : EntranceGap p d η) (hw : w ∈ ballN n (2*p.r))
    (hc : ‖f - flat (ub p)‖ < η) (he : Elliptic p n f (atBase p w)) :
    f = U k (atBase p w) := by
  have hn : ‖f‖ < d.A := by
    have h₀ := norm_sub_le (f - flat (ub p)) (-flat (ub p))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_flat] at h₀
    linarith [hη.1]
  have ha := (coord_le f 0).trans_lt hn
  have hw' : w ∈ ballN n d.Z := ⟨hw.1,hw.2.trans h.2.2.2.2.2.2.1⟩
  have hg := h.2.2.2.2.2.2.2.1 w hw'
  have hz := (hg.2.2 _ ha).2.2.2.2 p.b (by rw [abs_of_pos hb]; exact h.2.2.2.2.2.1)
  have hx : f = surface k (f 0) (atBase p w) := hz.2.2.2.2.2.2.2.2 f hn rfl he
  have hm : p.b = k.B (par (f 0) w) :=
    hz.2.2.2.2.2.2.1.mp (elliptic_mean (hx ▸ he))
  have ht : f 0 < k.af w := by
    have h₀ := (coord_le (f - flat (ub p)) 0).trans_lt hc
    simp at h₀
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw.2.le 2) h.2.1.le
    linarith [(abs_lt.mp h₀).2,hg.2.1,hη.2,neg_le_abs (k.af w),abs_nonneg (bf k w)]
  obtain ⟨hu,hl,hb'⟩ := h.negative_root hb hw
  exact hx.trans (congrArg (fun z => surface k z (atBase p w))
    (h.left_unique hw' ha hu ht hl (hm.symm.trans hb')))


end FoldManifolds
