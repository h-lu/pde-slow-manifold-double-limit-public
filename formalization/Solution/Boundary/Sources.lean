module
public import Solution.Boundary.Inactive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting the linearized difference into shift, boundary and feedback
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}

def jetShift (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (F : ℕ → D → Path)
    (x u : D) (j : ℕ) : Path := fun t =>
  let z := (u.fst,shiftedColumn p n e f F x u j t)
  obs p i (tilt p e x.fst j t •
    (rhsJac p n e t (readPrefix p n e f (j+1) x t) z - rhsJac p n e t (readPrefix p n e f j x t) z))

def JetBound (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (F : ℕ → D → Path)
    (x u : D) (j : ℕ) (P : ℝ) : Prop :=
  ∀ t ∈ stepInterval p e, pastWeight p e x.fst (j-1) t *
    (|u.fst| + ‖obs p i (shiftedColumn p n e f F x u j t)‖) ≤ P

theorem linear_shift_split (L L' : (ℝ × E) →L[ℝ] E) (r a : ℝ) (v w z : E) :
    r • (L' (a,w) - L (a,v)) - (r • (L' (a,v) - L (a,v)) + L' (0,z)) =
      L' (0,r • (w-v)-z) := by
  rw [← sub_sub,← smul_sub,sub_sub_sub_cancel_right,← map_sub,Prod.mk_sub_mk,sub_self,
    ← map_smul,← map_sub,Prod.smul_mk,Prod.mk_sub_mk,smul_zero,sub_zero]

namespace ColumnGate
variable (g : ColumnGate p l b C M e j H N) (h : ForceJets p l K b C M)
  (he : e ∈ Ioc 0 p.b) (hi : i ∈ Icc (-p.h) p.h)
include g h he hi

theorem jet_shift (hb : JetBound p n e i f F x u j P₀) :
    ShiftLoad p l b C M e x.fst j (readStep n f j x) P₀ (jetShift p n e i f F x u j) := by
  refine ⟨fun t ht => ⟨_,orderSize_nn p i (u.fst,shiftedColumn p n e f F x u j t),hb _ ht,?_⟩⟩
  simp only [jetShift,readPrefix_succ,Pi.add_apply,obs_smul hi.2]
  exact (h.shift_rows he g.parameter.2 g.row ht hi n _ _ _).scale he.1.le
    (by rw [abs_of_pos (tilt_pos _ _ _ _ _)])
    (by rw [abs_of_pos (tilt_pos _ _ _ _ _)])

theorem jet_feedback (ht : t ∈ stepInterval p e) (f : Frame) (x u : D) (n : ℕ) (F : ℕ → D → Path) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (jetRemainder p n e i f F x u j t)
      (obs p i (jetForce p n e f F x u j t) -
        (jetShift p n e i f F x u j + edgeFeedback p n e i f x u j) t) := by
  simp only [jetRemainder,jetDiff,jetForce,jetRhs,jetShift,edgeFeedback,Function.comp_apply,
    Pi.add_apply,Pi.sub_apply,tilting,← obsCL_apply hi.2]
  rw [← map_add,← map_sub,linear_shift_split]
  exact h.step_feedback he g.parameter.2 g.row ht hi n _ _

end ColumnGate


theorem ChainGate.jet_column (g : ChainGate p l b C M e H N R) (h : ForceJets p l K b C M)
    (hq : PrefixJets p n e f F) (hx : x ∈ wideSet p e) (hi : i ∈ Icc (-p.h) p.h)
    (hj : J p e ≤ j) (hd : |activeHigh p n e x j| ≤ 1)
    (hu : |u.fst| ≤ P₀) (hv : pastCost p l b C e x.fst*|u.fst| ≤ P₀)
    (ha : |lower p i (activeHigh p n e u) j| ≤ P₀)
    (hb : JetBound p n e i f F x u j P₀) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (columnCost N) (columnUniform p l b C M H) P₀
      |lower p i (activeHigh p n e u) j| |activeHigh p n e x j| 0 (jetRemainder p n e i f F x u j t) := by
  have hp := (abs_nonneg _).trans hu
  by_cases hj' : J p e ≤ j ∧ keeps n j
  · have gj := g.column j hj
    have hy := h.tilt_bounds g.parameter gj.toStepGate (wide_step hx)
      (hq.wide.extended hx j).continuous (hq.wide.mixed hx hj') hd
    obtain ⟨G,hG,he,hf⟩ := hq.inverse hx hj' hi.2 u
    refine gj.allowance h (wide_step hx) hy (gj.jet_shift h g.parameter hi hb) hG he
      ⟨le_rfl,hp⟩ (by rwa [← lower_coord p hi.2]) (by rw [lower_coord p hi.2])
      (gj.edge_charge h g.parameter hx hi hy hu hv) ?_ ht
    intro r hr
    rw [hf _ hr]
    exact gj.jet_feedback h g.parameter hi hr f x u n F
  rw [hq.idle_row hx hj' u ht hi.2]
  exact .zero g.parameter.1.le g.assembly.exp_nn g.assembly.uniform hp (abs_nonneg _)
    (abs_nonneg _) le_rfl


end FoldManifolds
