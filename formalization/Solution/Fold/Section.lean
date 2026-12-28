module
public import Solution.Fold.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The joint frozen graph with exhaustion on the entire common fluctuation ball
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem SectionGraph.frozen {p : Data} {n : ℕ} {Y : ℝ} {q : Bounds} {k : Critical}
    (h : SectionGraph p Y n q k) (ha : q.A ≤ Y) : FrozenGraph p n q k := by
  obtain ⟨hc,hC,hρ,hu,hH,hb,hz,hg,hr⟩ := h
  refine ⟨hc,hC,hρ,hu,hH,hb,hz,fun z hz => ?_,hr⟩
  obtain ⟨ha',he,hm⟩ := hg z hz
  refine ⟨ha',he,fun a ha' => ?_⟩
  obtain ⟨hB,hv,hd,hq,hf⟩ := hm a ha'
  refine ⟨hB,hv,hd,hq,fun v hv => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,h₇,h₈,hh⟩ := hf v hv
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,fun w hw => hh w ((norm_Q_le w).trans_lt (hw.trans_le ha))⟩

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

def crit (n : ℕ) (red : W → ℝ → X) (T : W → ℝ) : Critical :=
  ⟨d.G n,d.B n,h.af n,h.factor n,red,T⟩

def box (c C : ℝ) : Bounds := ⟨h.A,d.V,h.Z₀,h.H,c,C⟩

theorem margins (c C : ℝ) : FieldMargins p K d.Y (h.box c C) :=
  d.margins h.withinA le_rfl h.zslow

def floor := min h.c (min (Real.sqrt (h.C/2))⁻¹ h.attraction)
def ceiling := max (max h.C d.C) (max h.foldBound (max (Real.sqrt (h.c/2))⁻¹ h.factorCost))

theorem floor_pos : 0 < h.floor :=
  lt_min h.cpos (lt_min (inv_pos.mpr (Real.sqrt_pos.mpr (half_pos h.pos))) h.attraction_pos)

theorem ceiling_pos : 0 < h.ceiling :=
  h.pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem graph {c C : ℝ} (hc : c ∈ Ioc 0 h.floor) (hC : h.ceiling ≤ C)
    {r : ℝ} (hr : 2*r < h.Z₀) (n : ℕ) (red : W → ℝ → X) (T : W → ℝ) :
    SectionGraph {p with r := r} d.Y n (h.box c C) (h.crit n red T) := by
  obtain ⟨hc₁,hc₂,hc₃⟩ : c ≤ h.c ∧ c ≤ (Real.sqrt (h.C/2))⁻¹ ∧ c ≤ h.attraction := by
    simpa only [floor,le_min_iff] using hc.2
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ : (h.C ≤ C ∧ d.C ≤ C) ∧ h.foldBound ≤ C ∧
      (Real.sqrt (h.c/2))⁻¹ ≤ C ∧ h.factorCost ≤ C := by
    simpa only [ceiling,max_le_iff] using hC
  refine ⟨hc.1,h.ceiling_pos.trans_le hC,(le_max_right _ _).trans_lt h.upper,
    (le_max_left _ _).trans_lt h.upper,h.hpos,d.vertical,hr,fun z hz => ?_,
    fun z hz x hx => ?_,fun v hp hv => ?_,h.entry_field n,fun z hz => ?_⟩
  · have ht : ‖z‖ < h.Z₀ := hz.2
    have hz' := ht.trans_le h.room.2
    have hz₁ := ht.trans_le h.zle
    have hz₂ := ht.trans_le h.zslow
    refine ⟨(lt_add_of_pos_right _ h.tpos).trans (h.width n z ht),
      (h.displacement n hz').trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)),
      fun a ha => ?_⟩
    have ha' := lt_of_lt_of_le ha h.withinA
    have hu := h.inside ha' hz'
    have hb := (h.jets n).mono le_rfl h₁
    refine ⟨⟨hb.smooth _ hu,hb.bound _ hu⟩,(h.root n).size _ hu,
      hc₁.trans ((h.curvature n a ha' z hz').trans_eq
        (horizontal_twice (h.jets n) ha' hz₁).symm),h.strict n hz' ha',fun b hv => ?_⟩
    have hv' : |b| < d.V := hv
    have hx := slowPatch_label a (hv'.trans d.vroom) hz₂
    have hg := (d.graph_jets n).mono le_rfl h₂
    refine ⟨⟨hg.smooth _ hx,hg.bound _ hx⟩,d.graph_domain n hv'.le hz₂ a,
      d.graph_retained _ hx,d.graph_mean _ hx,d.graph_strict _ hx,?_,
      d.graph_regular n ha'.le hv'.le hz₂,h.zero_iff n ha' hz₁ hv',
      d.graph_invariant n ha'.le hv'.le hz₂,fun w hw => d.graph_exhaust ha'.le hv'.le hz₂ hw.le⟩
    rintro rfl
    change d.G n (par a (vOf b 0)) = 0
    rw [vOf,ext_zero,add_zero,d.graph_flat _ _ (hv'.trans d.vroom)]
  · have hf := h.factor_bounds n hz.2 hx
    exact ⟨⟨hc₂.trans hf.1,hf.2.trans h₄⟩,fun z' hz' x' hx' =>
      (h.factor_diff n hz.2 hz'.2 hx hx').trans (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _))⟩
  · exact ⟨h.left_inside hv,h.stationary hp hv,(h.attracts hv).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg hc₃) (Real.sqrt_nonneg _))⟩
  · obtain ⟨hv,hp⟩ := h.entry n (hz.2.trans hr)
    exact ⟨hv,hp,(h.smooth_field hv hp).of_le (by norm_num)⟩

end BranchPlan

theorem Sections.branch (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hK : AlgebraBound p K) (hR : Admissible p.R) :
    ∃ d : FrozenPlan p K, Nonempty (BranchPlan d) := by
  obtain ⟨_,_,_,_,ht⟩ := hs.sectionBox
  obtain ⟨d⟩ := ht.plan hh hL hK
  obtain ⟨q⟩ := d.zeroPlan
  obtain ⟨f⟩ := q.fold hR
  obtain ⟨u,_⟩ := f.branch d.upper le_rfl
  exact ⟨d,⟨u⟩⟩

theorem Sections.common_graph (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hK : AlgebraBound p K) (hR : Admissible p.R) :
    ∃ q : Bounds, ∃ Y > 0, FieldMargins p K Y q ∧ 0 < q.Z ∧
      ∀ n, ∀ red T, ∃ k : Critical, k.red = red ∧ k.T = T ∧
        ∀ r, 2*r < q.Z → SectionGraph {p with r := r} Y n q k := by
  obtain ⟨d,⟨h⟩⟩ := hs.branch hh hL hK hR
  refine ⟨h.box h.floor h.ceiling,d.Y,d.ypos,h.margins _ _,h.room.1,
    fun n red T => ⟨h.crit n red T,rfl,rfl,fun r hr => ?_⟩⟩
  exact h.graph ⟨h.floor_pos,le_rfl⟩ le_rfl hr n red T

end FoldManifolds
