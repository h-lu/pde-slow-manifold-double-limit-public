module
public import Solution.Scalar.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The isolating interval at the prescribed entrance section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- The size condition leaves room for the full isolating interval. -/
structure EntrySize (A β : ℝ) : Prop where
  pos : 0 < β
  inside : β < A
  root : 2 * Real.sqrt β < A

variable {R : Reaction} {l : ℕ} {b C A β : ℝ}

theorem small_entry_size {A : ℝ} (hA : 0 < A) :
    ∃ u > 0, ∀ β ∈ Ioo 0 u, EntrySize A β := by
  have ht : ∀ᶠ β : ℝ in 𝓝[>] 0, 2*Real.sqrt β < A :=
    ((show ContinuousAt (fun β => 2*Real.sqrt β) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hA)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hs⟩ := (nhdsGT_basis _).eventually_iff.mp
    (ht.and ((eventually_lt_nhds hA).filter_mono nhdsWithin_le_nhds))
  exact ⟨u,hu,fun β hβ => ⟨hβ.1,(hs hβ).2,(hs hβ).1⟩⟩

namespace ScalarBox
variable (h : ScalarBox R b C A l) (hs : EntrySize A β)
include h hs

theorem entry_sign :
    0 < R.f (-2*Real.sqrt β,β,0) ∧ R.f (-Real.sqrt β/2,β,0) < 0 := by
  have ht := hs.root
  have hp := Real.sqrt_pos.mpr hs.pos
  have he := Real.sq_sqrt hs.pos.le
  have h₁ : |-2*Real.sqrt β| ≤ A := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |-Real.sqrt β/2| ≤ A := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : -A ≤ 0 := neg_nonpos.mpr h.pos.le
  constructor
  · linarith [(h.axial h₁).1,(h.variation_v h₁ hv hs.inside.le hs.pos.le).1, hs.pos]
  · linarith [(h.axial h₂).2,(h.variation_v h₂ hv hs.inside.le hs.pos.le).2, hs.pos]

theorem entry_geometry {a e : ℝ} (ha : a ∈ Icc (-2*Real.sqrt β) (-Real.sqrt β/2))
    (he : |e| ≤ β) : |a| < A ∧ ‖(a,β,e)‖ ≤ A ∧ fu R (a,β,e) < 0 := by
  have hp := Real.sqrt_pos.mpr hs.pos
  have ht := hs.root
  have hua := ha.1
  have hub := ha.2
  have hm : |a| < A := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hb : |β| ≤ A := by rw [abs_of_pos hs.pos]; exact hs.inside.le
  refine ⟨hm,(box_norm _ _ _ _).mpr ⟨hm.le,hb,he.trans hs.inside.le⟩,?_⟩
  have h₁ := h.neg_fu (a := a) ⟨(abs_lt.mp hm).1.le,by linarith⟩ hb
    (e := e) (he.trans (le_abs_self _))
  rw [abs_of_pos hs.pos] at h₁
  have h₂ : C*Real.sqrt β < 1/8 :=
    (mul_lt_mul_of_pos_left (by linarith : Real.sqrt β < A) h.cost_pos).trans h.size.first
  have h₃ : C*β < (1/8)*Real.sqrt β := by
    linarith [mul_lt_mul_of_pos_right h₂ hp, congrArg (C*·) (Real.sq_sqrt hs.pos.le)]
  linarith

theorem entry_solve {e z : ℝ} (he : |e| ≤ β) (hz₁ : z < R.f (-2*Real.sqrt β,β,e))
    (hz₂ : R.f (-Real.sqrt β/2,β,e) < z) :
    ∃! a, a ∈ Ioo (-2*Real.sqrt β) (-Real.sqrt β/2) ∧ R.f (a,β,e) = z := by
  let f := fun a => R.f (a,β,e)
  let I := Icc (-2*Real.sqrt β) (-Real.sqrt β/2)
  have hd : ∀ a ∈ I, HasDerivAt f (fu R (a,β,e)) a :=
    fun a ha => hasDerivAt_fast_u (h.smooth (h.entry_geometry hs ha he).2.1).1
  have hc : ContinuousOn f I := fun _ ha => (hd _ ha).continuousAt.continuousWithinAt
  have hi : StrictAntiOn f I := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc ?_
    intro a ha
    rw [(hd a (interior_subset ha)).deriv]
    exact (h.entry_geometry hs (interior_subset ha) he).2.2
  have h₀ : -2*Real.sqrt β ≤ -Real.sqrt β/2 := by linarith [Real.sqrt_nonneg β]
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Ioo' h₀ hc (show z ∈ Ioo _ _ from ⟨hz₂,hz₁⟩)
  exact ⟨a,⟨ha,hfa⟩,fun _ h' => hi.injOn (Ioo_subset_Icc_self h'.1)
    (Ioo_subset_Icc_self ha) (h'.2.trans hfa.symm)⟩

theorem prepared_roots (m : ℝ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃! u, u ∈ Ioo (-2*Real.sqrt β) (-Real.sqrt β/2) ∧
      R.f (u,β,e) = e*m := by
  have hc : ∀ a ∈ Icc (-2*Real.sqrt β) (-Real.sqrt β/2),
      ContinuousAt (fun e => R.f (a,β,e)) 0 := by
    intro a ha
    have ht := h.entry_geometry hs ha (e := 0) (by simpa using hs.pos.le)
    exact (h.smooth ht.2.1).1.continuousAt.comp
      (f := fun e => (a,β,e)) (by fun_prop)
  have h₀ : -2*Real.sqrt β ≤ -Real.sqrt β/2 := by linarith [Real.sqrt_nonneg β]
  have hd : ContinuousAt (fun e => e*m) 0 := by fun_prop
  have hl := hd.eventually_lt (hc _ (left_mem_Icc.mpr h₀)) (by simpa using (h.entry_sign hs).1)
  have hr := (hc _ (right_mem_Icc.mpr h₀)).eventually_lt hd (by simpa using (h.entry_sign hs).2)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hs.pos).filter_mono nhdsWithin_le_nhds,
    hl.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds] with e he₀ he he₁ he₂
  exact h.entry_solve hs (by simpa [abs_of_pos (show 0 < e from he₀)] using he.le) he₁ he₂

end ScalarBox

theorem entry_results (p : Data) (h : ScalarBox p.R b C A l) (hs : EntrySize A p.b) :
    (∃! u, u ∈ rootWindow p ∧ p.R.f (u,p.b,0) = 0) ∧ |ub p| < A ∧ pb p < 0 ∧ qb p < 0 ∧
      ∀ᶠ e in 𝓝[>] (0:ℝ), ∃! u, entryRoot p e u := by
  obtain ⟨hl,hr⟩ := h.entry_sign hs
  have hs₀ := h.entry_solve hs (e := 0) (by simpa using hs.pos.le) hl hr
  have hub : ub p ∈ rootWindow p ∧ p.R.f (ub p,p.b,0) = 0 :=
    Classical.epsilon_spec hs₀.exists
  obtain ⟨ha,hm,hf⟩ := h.entry_geometry hs (Ioo_subset_Icc_self hub.1) (e := 0)
    (by simpa using hs.pos.le)
  have hc := (h.smooth hm).1
  refine ⟨hs₀,ha,?_,?_,?_⟩
  · rw [pb, (hasDerivAt_fast_u hc).deriv]; exact hf
  · rw [qb, (hasDerivAt_fast_v hc).deriv]
    exact (h.Fv hm).2.trans_lt (by norm_num)
  · simpa only [entryRoot, rootWindow, mul_div_assoc] using
      h.prepared_roots hs (qb p / pb p)

end FoldManifolds
