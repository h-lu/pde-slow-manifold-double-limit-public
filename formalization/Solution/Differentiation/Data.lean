module
public import Solution.Differentiation.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation of the selected row and all terminal conditions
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

def jetDiff (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path) (x u : D) (j : ℕ) :=
  tilting p e x.fst j (shiftedColumn p n e f F x u (j+1) - shiftedColumn p n e f F x u j)

def edgeInput (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x u : D) (j : ℕ) :=
  u.fst • tilting p e x.fst j
    (evalForce p n e (readPrefix p n e f (j+1) x) - evalForce p n e (readPrefix p n e f j x))

def EdgeMatch (p : Data) (e : ℝ) (j : ℕ) (V B : Path) :=
  ∀ m, (V (edgeFast p e j m)).fst m = (B (edgeFast p e j m)).fst m ∧
    (m ≠ j → (V (edgeSlow p e j m)).snd m = (B (edgeSlow p e j m)).snd m)

namespace PrefixJets
variable (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
include q hx

theorem row (hj : J p e ≤ j ∧ keeps n j) (u : D) :
    (jetDiff p n e f F x u j x.fst).snd j = activeHigh p n e u j := by
  let g := evalPrefix p n e f (j+1) - evalPrefix p n e f j
  let A := fderiv ℝ (evalPrefix p n e f (j+1)) x - fderiv ℝ (evalPrefix p n e f j) x
  have hd : HasFDerivAt g A x :=
    ((q.smooth hx _).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((q.smooth hx _).differentiableAt one_ne_zero).hasFDerivAt
  let L := coeffCL j ∘L activeHigh p n e
  have hh : HasFDerivAt (⇑L) (slowRow j ∘L A) x := by
    refine ((slowRow j).hasFDerivAt.comp x hd).congr_of_eventuallyEq ?_
    filter_upwards [(wide_open p e).eventually_mem hx] with y hy
    have he : g y = readStep n f j y y.fst := by
      rw [show g y = _ - _ from rfl,evalPrefix,evalPrefix,readPrefix_succ,Pi.add_apply,add_sub_cancel_left]
    rw [Function.comp_apply,he]
    exact (q.wide.mixed hy hj).data.1.symm
  have hv := DFunLike.congr_fun (hh.unique L.hasFDerivAt) u
  rw [ContinuousLinearMap.comp_apply,show A = _ from rfl,sub_apply,q.derivative hx,q.derivative hx] at hv
  rw [jetDiff,tilting,tilt_self,one_smul]
  exact hv

theorem fixed_row (j : ℕ) (ht : t ∈ stepInterval p e) (T : E →L[ℝ] ℝ)
    (hz : ∀ y ∈ wideSet p e, T (readStep n f j y t) = 0) (u : D) :
    T (pathColumn (readPrefix p n e f (j+1)) x t u) =
      T (pathColumn (readPrefix p n e f j) x t u) := by
  have hd := T.hasFDerivAt.comp x (q.evaluation hx (j+1) ht)
  have hh := T.hasFDerivAt.comp x (q.evaluation hx j ht)
  have he : (T ∘ (fun z => readPrefix p n e f j z t)) =ᶠ[𝓝 x]
      (T ∘ (fun z => readPrefix p n e f (j+1) z t)) := by
    filter_upwards [(wide_open p e).eventually_mem hx] with y hy
    rw [Function.comp_apply,Function.comp_apply,readPrefix_succ,Pi.add_apply,map_add,hz _ hy,add_zero]
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).unique hh) u

theorem edge_row (j : ℕ) (ht : t ∈ stepInterval p e) (T : E →L[ℝ] ℝ) (a : ℝ)
    (hz : ∀ y ∈ wideSet p e, T (readStep n f j y t) = 0)
    (hc : ∀ k, T (F k x t) = -a*T (readPrefix p n e f k x t) +
      T (evalForce p n e (readPrefix p n e f k x) t)) (u : D) :
    T (jetDiff p n e f F x u j t) = T (edgeInput p n e f x u j t) := by
  have he : T (readPrefix p n e f (j+1) x t) = T (readPrefix p n e f j x t) := by
    rw [readPrefix_succ,Pi.add_apply,map_add,hz _ hx,add_zero]
  simp only [jetDiff,edgeInput,tilting,Pi.sub_apply,Pi.smul_apply,shiftedColumn,map_smul,
    map_sub,map_add,smul_eq_mul,q.fixed_row hx j ht T hz u,hc,he]
  ring

theorem edge_data (hj : J p e ≤ j ∧ keeps n j) (u : D) :
    EdgeMatch p e j (jetDiff p n e f F x u j) (edgeInput p n e f x u j) := by
  intro m
  constructor
  · have ht : edgeFast p e j m ∈ stepInterval p e := edge_mem q.interval.le _
    exact q.edge_row hx j ht (fastRow m) (μ p m)
      (fun _ hy => ((q.wide.mixed hy hj).data.2 m).1) (fun k => (q.compatible hx k ht m).1) u
  · intro hm
    have ht : edgeSlow p e j m ∈ stepInterval p e := edge_mem q.interval.le _
    exact q.edge_row hx j ht (slowRow m) (e*μ p m)
      (fun _ hy => ((q.wide.mixed hy hj).data.2 m).2 hm) (fun k => (q.compatible hx k ht m).2) u

end PrefixJets


def jetRhs (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path) (x u : D) (j : ℕ) : Path :=
  fun t => rhsJac p n e t (readPrefix p n e f j x t) (u.fst,shiftedColumn p n e f F x u j t)

def jetForce (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (F : ℕ → D → Path) (x u : D) (j : ℕ) :=
  tilting p e x.fst j (jetRhs p n e f F x u (j+1) - jetRhs p n e f F x u j)

theorem PrefixJets.heat (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e) (j : ℕ) (u : D) :
    ∃ G, Continuous G ∧ EqOn G (jetForce p n e f F x u j) (stepInterval p e) ∧
      ShiftHeat p e j (jetDiff p n e f F x u j) G := by
  have hv := Evolution.difference (q.variation hx (j+1) u) (q.variation hx j u)
  let B := jetForce p n e f F x u j
  have hc : ContinuousOn B (stepInterval p e) := tilting_continuous _ _ _ _ hv.2.2.1
  let G := extendPath q.interval.le (pathOf p e B)
  have he : EqOn G B (stepInterval p e) := by
    intro t ht
    rw [show G t = _ from extendPath_mem _ _ ht]
    exact pathOf_apply hc _
  exact ⟨G,extendPath_continuous _ _,he,
    (shiftHeat_iff hv.2.1 hv.2.2.1 he).mpr hv.2.2.2.2⟩


end FoldManifolds
