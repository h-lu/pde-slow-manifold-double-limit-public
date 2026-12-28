module
public import Solution.Boundary.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vanishing columns outside the retained active range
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

theorem Compatible.unique {x f v w : E} (hv : Compatible p e x f v) (hw : Compatible p e x f w) :
    v = w :=
  pt_ext (eq_of_coords fun j => (hv j).1.trans (hw j).1.symm)
    (eq_of_coords fun j => (hv j).2.trans (hw j).2.symm)

theorem WideSteps.idle (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
    (hj : ¬ (J p e ≤ j ∧ keeps n j)) :
    readPrefix p n e f (j+1) x = readPrefix p n e f j x := by
  rw [readPrefix_succ,hf.inactive hx hj,add_zero]

theorem WideSteps.start_eq (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
    (hj : j ≤ J p e) : readPrefix p n e f j x = started p n e f x.snd := by
  induction j with
  | zero => exact readPrefix_zero _ _ _ _ _
  | succ j ih =>
    rw [hf.idle hx (fun h' => by omega)]
    exact ih (by omega)

theorem WideSteps.edge_zero (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
    (hj : ¬ (J p e ≤ j ∧ keeps n j)) (u : D) : jetEdge p n e f x u j = 0 := by
  have h₀ : edgeInput p n e f x u j = 0 := by
    rw [edgeInput,hf.idle hx hj,sub_self]
    funext t
    simp [tilting]
  funext t
  simp only [jetEdge,h₀,edgeLift,edgePart,Pi.add_apply,Pi.zero_apply,WithLp.zero_fst,WithLp.zero_snd,
    map_zero,show pt 0 0 = 0 by rfl,zero_add]

theorem PrefixJets.idle (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
    (hj : ¬ (J p e ≤ j ∧ keeps n j)) (u : D) (ht : t ∈ stepInterval p e) :
    shiftedColumn p n e f F x u (j+1) t = shiftedColumn p n e f F x u j t := by
  have hd := q.compatible hx (j+1) ht
  dsimp only at hd
  rw [q.wide.idle hx hj] at hd
  have hh : (fun y => readPrefix p n e f (j+1) y t) =ᶠ[𝓝 x]
      (fun y => readPrefix p n e f j y t) := by
    filter_upwards [(wide_open p e).eventually_mem hx] with y hy
    rw [q.wide.idle hy hj]
  rw [shiftedColumn,shiftedColumn,hd.unique (q.compatible hx j ht),pathColumn,pathColumn,hh.fderiv_eq]

theorem PrefixJets.idle_row (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
    (hj : ¬ (J p e ≤ j ∧ keeps n j)) (u : D) (ht : t ∈ stepInterval p e) (hi : i ≤ p.h) :
    jetRemainder p n e i f F x u j t = 0 := by
  rw [jetRemainder,q.wide.edge_zero hx hj,sub_zero,Function.comp_apply,jetDiff,tilting,
    Pi.sub_apply,q.idle hx hj u ht,sub_self,smul_zero,obs_zero hi]

end FoldManifolds

