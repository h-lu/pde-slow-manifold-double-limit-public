module
public import Solution.FixedRank.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limits of shifted variations on a fixed Fourier band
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
  (g : BandColumn p l b C M e j H N) (hr : Tendsto r φ atTop)
  (hdg : ∀ n, keeps n j → DiagonalTest p n e j (N^6))
  (ht : ∀ᶠ i in φ, s i ∈ stepInterval p e) (hs : Tendsto s φ (𝓝 τ))
  (hτ : τ ∈ stepInterval p e)
include h he g hr hdg ht hs hτ

theorem band_variation_limit (hA : PathLimit p e φ A Y) (hB : PathLimit p e φ B Z)
    (hz : ∀ᶠ i in φ, Extended p (r i) e (past p e) (last p e) (B i))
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
    refine band_solution_limit g.toBandGate ht hs hτ (G := fun i => G₂ i-G₁ i)
      ((hV.and hU).mono fun i hi => Evolution.difference hi.1 hi.2)
      (Evolution.difference hF hP) hb hb' hc hG ha ?_
    intro W hW
    have hm : PathLimit p e φ (fun i => U i+W i) F := by
      simpa only [add_sub_cancel] using h₀.add hW
    refine ⟨_,(hB.jac hm h he hr hd).sub (hA.jac h₀ h he hr hd),?_⟩
    filter_upwards [hz,hr.eventually (eventually_gt_atTop j)] with i hi hj
    have hv := (hdg _ (.inr hj)).linear h he g.toBandGate hi.continuous
      (fun _ ht => hi.fluc ht) (i := p.h) ⟨by linarith [h.order],le_rfl⟩ (V i-U i-W i)
    simp only [show obs p p.h = id from funext (fun x => obs_self p x),Function.id_comp,id_eq] at hv
    apply hv.congr
    intro t _
    simp only [G₂,G₁,Pi.sub_apply,Pi.add_apply,sub_sub_sub_cancel_right,← map_sub,
      Prod.mk_sub_mk,sub_self,sub_add_eq_sub_sub]
  simpa only [sub_add_cancel] using hu.add h₀

end ForceJets

end FoldManifolds

