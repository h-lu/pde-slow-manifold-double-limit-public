module
public import Solution.Fold.Factor
public import Solution.Limits.Healthy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The stationary attractor selected by the left inverse
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

def gap (n : ℕ) (v : X) := v 0 - h.level n (tail v)
def strip (n : ℕ) : Set X :=
  {v | |v 0| < d.V ∧ ‖tail v‖ < h.Z₀ ∧ h.gap n v ∈ Ico 0 h.H}
def left (n : ℕ) (v : X) :=
  let x := Real.sqrt (h.gap n v)
  h.af n (tail v) - x*h.factor n (par x (tail v))
def field (n : ℕ) (v : X) := flat (h.left n v) + d.G n (par (h.left n v) v)

theorem sqrt_mem (hv : v ∈ h.strip n) :
    Real.sqrt (h.gap n v) ∈ Ico 0 (Real.sqrt h.H) :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_lt_sqrt hv.2.2.1 hv.2.2.2⟩

theorem left_eq (hv : v ∈ h.strip n) :
    h.left n v = h.af n (tail v) - h.offset n (Real.sqrt (h.gap n v)) (tail v) := by
  rw [left,h.offset_eq _ hv.2.1 (h.sqrt_mem hv)]

theorem left_inside (hv : v ∈ h.strip n) : |h.left n v| < h.A := by
  rw [h.left_eq hv]; exact h.insideA _ hv.2.1 (h.inverse _ hv.2.1 (h.sqrt_mem hv)).1

theorem left_root (hv : v ∈ h.strip n) :
    d.B n (par (h.left n v) (tail v)) = v 0 := by
  have hi := h.offset_rise n hv.2.1 (h.sqrt_mem hv)
  rw [FoldPlan.rise,Real.sq_sqrt hv.2.2.1,gap] at hi
  rw [h.left_eq hv,gap]
  linarith

theorem stationary (hp : P n v = v) (hv : v ∈ h.strip n) :
    Elliptic p n (h.field n v) v := by
  have ha := (h.left_inside hv).trans_le h.withinA
  have hf := (h.zero_iff n ha (hv.2.1.trans_le h.zle) hv.1).mpr (h.left_root hv).symm
  have he := d.graph_stationary ha.le hv.1.le (hv.2.1.trans_le h.zslow)
    (show clip n (tail v) = tail v by rw [clip_tail,hp]) hf
  rw [vOf_decompose] at he
  exact he

theorem entry (n : ℕ) (hz : ‖z‖ < h.Z₀) :
    atBase p z ∈ h.strip n ∧ 0 < h.gap n (atBase p z) := by
  have hi := h.entrance n z hz
  have hb := d.tests.sections.1
  simp only [atBase,strip,mem_ofPred_eq,vOf_zero_apply,tail_vOf,gap,abs_of_pos hb]
  exact ⟨⟨d.vertical,hz,hi.1.le,hi.2⟩,hi.1⟩

theorem flat_left (n : ℕ) : h.left n (flat p.b) = ub p := by
  have hz : ‖(0:W)‖ < h.Z₀ := by simpa using h.room.1
  have hv := (h.entry n hz).1
  rw [atBase,vOf,ext_zero,add_zero] at hv
  rw [h.left_eq hv,h.inverse_eq hv.2.1 (h.sqrt_mem hv) ⟨abs_nonneg _,h.length.le⟩
    (by simp [FoldPlan.distanceHeight,h.rise_base,gap])]
  simp [abs_of_neg d.tests.sections.negative]

theorem entry_field (n : ℕ) : h.field n (flat p.b) = flat (ub p) := by
  have hb : |p.b| < d.V₁ := by rw [abs_of_pos d.tests.sections.1]; exact d.vertical.trans d.vroom
  rw [field,h.flat_left,d.graph_flat n _ hb,add_zero]

end BranchPlan

end FoldManifolds
