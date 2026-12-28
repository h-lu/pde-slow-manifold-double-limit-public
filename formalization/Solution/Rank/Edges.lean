module
public import Solution.Rank.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The distinguished slow row and the end data of the material variation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t K b C M H N δ R : ℝ} {l n j : ℕ}
  {r : ι → ℕ} {κ : ℕ → Critical} {v w : ι → W} {z a : W} {k : Critical} {A : ℝ → ℝ}
  {S : Family}
variable {f : Frame} {F : ℕ → D → Path} {x y : D} {u X₀ : ι → D} {T : ℕ → ℕ → D → Path}

theorem activeHigh_limit (p : Data) (e : ℝ) (hr : Tendsto r φ atTop)
    (hx : Tendsto X₀ φ (𝓝 x)) (hj : J p e ≤ j) :
    Tendsto (fun i => activeHigh p (r i) e (X₀ i) j) φ (𝓝 (activeHigh p pde e x j)) := by
  have hh := ((coeffCL j).continuous.tendsto _).comp
    ((extLI.continuous.tendsto _).comp ((labelCL.continuous.tendsto _).comp hx))
  rw [activeHigh_apply,clip_pde,high_active hj]
  refine hh.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop j)] with i hi
  rw [activeHigh_apply,high_active hj,ext_clip,P_apply,ite_eq_left (show keeps (r i) j from Or.inr hi)]
  rfl

theorem material_edges {e₁ : ℝ} {P Y : Path} (h : EdgeMatch p e j (tilting p e t j P)
    (e₁ • tilting p e t j Y)) : EdgeMatch p e j P (e₁ • Y) := by
  intro m
  have hh := h m
  simp only [tilting,Pi.smul_apply,WithLp.smul_fst,WithLp.smul_snd,
    lp.coeFn_smul,smul_eq_mul] at hh ⊢
  constructor
  · exact mul_left_cancel₀ (tilt_pos p e t j _).ne'
      (hh.1.trans (mul_left_comm _ _ _))
  intro hm
  exact mul_left_cancel₀ (tilt_pos p e t j _).ne' ((hh.2 hm).trans (mul_left_comm _ _ _))

namespace PrefixJets
variable (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
  (hj : J p e ≤ j ∧ keeps n j)
include q hx hj

theorem step_row :
    ((readPrefix p n e f (j+1) x-readPrefix p n e f j x) x.fst).snd j = activeHigh p n e x j := by
  rw [readPrefix_succ,add_sub_cancel_left]
  exact (q.wide.mixed hx hj).data.1

theorem step_edges : EdgeMatch p e j (readPrefix p n e f (j+1) x-readPrefix p n e f j x) 0 := by
  rw [readPrefix_succ,add_sub_cancel_left]
  exact (q.wide.mixed hx hj).data.2

theorem material_row (y : D) :
    ((shiftedColumn p n e f F x y (j+1)-shiftedColumn p n e f F x y j) x.fst).snd j =
      activeHigh p n e y j := by
  have hh := q.row hx hj y
  rwa [jetDiff,tilting,tilt_self,one_smul] at hh

theorem material_boundary (y : D) : EdgeMatch p e j
    (shiftedColumn p n e f F x y (j+1)-shiftedColumn p n e f F x y j)
    (y.fst • (evalForce p n e (readPrefix p n e f (j+1) x) -
      evalForce p n e (readPrefix p n e f j x))) :=
  material_edges (t := x.fst) (q.edge_data hx hj y)

end PrefixJets

end FoldManifolds

