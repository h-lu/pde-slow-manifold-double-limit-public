module
public import Solution.Rank.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong limits for one mixed update of a solution and its first variation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}
variable {l n j : ℕ} {K b C M H N δ τ : ℝ} {r : ι → ℕ} {x y : E} {u : ι → E}
variable {U V G G' : ι → Path} {P F : Path} {a R ε : ℝ}

variable {W₀ : Path} {d : ι → ℝ}
namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g : ColumnGate p l b C M e j H N) (hr : Tendsto r φ atTop)
  (ht : ∀ᶠ i in φ, s i ∈ stepInterval p e) (hs : Tendsto s φ (𝓝 τ))
  (hτ : τ ∈ stepInterval p e)
include h he g hr ht hs hτ

theorem solution_step_limit (hA : ∀ᶠ i in φ, Extended p (r i) e (past p e) (last p e) (A i))
    (hB : ∀ᶠ i in φ, Extended p (r i) e (past p e) (last p e) (B i))
    (hY : Extended p pde e (past p e) (last p e) Y)
    (hZ : Extended p pde e (past p e) (last p e) Z)
    (h₀ : PathLimit p e φ A Y)
    (hb : ∀ᶠ i in φ, EdgeMatch p e j (B i-A i) 0) (hb' : EdgeMatch p e j (Z-Y) 0)
    (ha : Tendsto (fun i => ((B i-A i) (s i)).snd j) φ (𝓝 (((Z-Y) τ).snd j))) :
    PathLimit p e φ B Z := by
  have hu : PathLimit p e φ (fun i => B i-A i) (Z-Y) := by
    refine mixed_solution_limit g.response ht hs hτ
      (G := fun i => evalForce p (r i) e (B i)-evalForce p (r i) e (A i))
      ((hB.and hA).mono fun i hi => hi.1.evolution.full.difference hi.2.evolution.full)
      (hZ.evolution.difference hY.evolution) hb hb' continuousOn_const PathLimit.zero ha ?_
    intro V hV
    have hm : PathLimit p e φ (fun i => A i+V i) Z := by
      simpa only [add_sub_cancel] using h₀.add hV
    refine ⟨_,(hm.force h he hr).sub (h₀.force h he hr),?_⟩
    refine Eventually.of_forall fun i t ht' => ?_
    have hv := h.step_source he g.parameter.2 g.row ht'
      (i := p.h) ⟨by linarith [h.order],le_rfl⟩ (r i) (B i t) ((A i+V i) t)
    rw [obs_self,obs_self] at hv
    simp only [Pi.sub_apply,evalForce,sub_sub_sub_cancel_right]
    rw [← sub_add_eq_sub_sub]
    exact hv
  simpa only [sub_add_cancel] using hu.add h₀

theorem variation_step_limit (hA : PathLimit p e φ A Y) (hB : PathLimit p e φ B Z)
    (hd : Tendsto d φ (𝓝 a))
    (hU : ∀ᶠ i in φ, VarPath p (r i) e (A i) (d i) (U i))
    (hV : ∀ᶠ i in φ, VarPath p (r i) e (B i) (d i) (V i))
    (hP : VarPath p pde e Y a P) (hF : VarPath p pde e Z a F)
    (h₀ : PathLimit p e φ U P)
    (hb : ∀ᶠ i in φ, EdgeMatch p e j (V i-U i) (G i)) (hb' : EdgeMatch p e j (F-P) W₀)
    (hc : ContinuousOn W₀ (stepInterval p e)) (hG : PathLimit p e φ G W₀)
    (ha : Tendsto (fun i => ((V i-U i) (s i)).snd j) φ (𝓝 (((F-P) τ).snd j))) :
    PathLimit p e φ V F := by
  have hu : PathLimit p e φ (fun i => V i-U i) (F-P) := by
    let G₁ := fun i t => rhsJac p (r i) e t (A i t) (d i,U i t)
    let G₂ := fun i t => rhsJac p (r i) e t (B i t) (d i,V i t)
    refine mixed_solution_limit g.response ht hs hτ (G := fun i => G₂ i-G₁ i)
      ((hV.and hU).mono fun i hi => Evolution.difference hi.1 hi.2)
      (Evolution.difference hF hP) hb hb' hc hG ha ?_
    intro W hW
    have hm : PathLimit p e φ (fun i => U i+W i) F := by
      simpa only [add_sub_cancel] using h₀.add hW
    refine ⟨_,(hB.jac hm h he hr hd).sub (hA.jac h₀ h he hr hd),?_⟩
    refine Eventually.of_forall fun i t ht' => ?_
    have hv := h.step_feedback he g.parameter.2 g.row ht'
      (i := p.h) ⟨by linarith [h.order],le_rfl⟩ (r i) (B i t) ((V i-U i-W i) t)
    rw [obs_self,obs_self] at hv
    simp only [G₂,G₁,Pi.sub_apply,Pi.add_apply,sub_sub_sub_cancel_right,← map_sub,
      Prod.mk_sub_mk,sub_self,sub_add_eq_sub_sub]
    exact hv
  simpa only [sub_add_cancel] using hu.add h₀

end ForceJets

end FoldManifolds

