module
public import Solution.Rank.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong consistency of the projected right hand side and its variations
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

theorem restrictPair_tendsto (y : E) :
    Tendsto (fun n => restrictPair n y) atTop (𝓝 y) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  exact (T.continuous.tendsto (y.fst,y.snd)).comp
    ((P_tendsto y.fst).prodMk_nhds (P_tendsto y.snd))

theorem rank_restrict (hr : Tendsto r φ atTop) (hu : Tendsto u φ (𝓝 y)) :
    Tendsto (fun i => restrictPair (r i) (u i)) φ (𝓝 y) := by
  have h₁ := (restrictPair_tendsto y).comp hr
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu _ (half_pos hε),
    Metric.tendsto_nhds.mp h₁ _ (half_pos hε)] with i hi hi'
  refine (dist_triangle _ (restrictPair (r i) y) _).trans_lt
    ((add_lt_add ?_ hi').trans_eq (add_halves ε))
  rw [dist_eq_norm,← map_sub]
  rw [dist_eq_norm] at hi
  exact (restrictPair_norm _ _).trans_lt hi

theorem Subrank.rhsJac (h : Subrank n j) (hf : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ stepInterval p e) (x : E) (v : ℝ × E) :
    restrictPair n (FoldManifolds.rhsJac p j e t x v) = FoldManifolds.rhsJac p n e t x v := by
  have hd := (restrictPair n).hasFDerivAt.comp (t,x)
    ((hf.rhs_smooth he ht j x).differentiableAt one_ne_zero).hasFDerivAt
  have hh : restrictPair n ∘ rhsMap p j e = rhsMap p n e := by
    ext1 z
    exact h.cutForce p e _ _
  rw [hh] at hd
  exact DFunLike.congr_fun hd.fderiv.symm v

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem rank_force (hr : Tendsto r φ atTop) (ht : t ∈ stepInterval p e)
    (hs : Tendsto s φ (𝓝 t)) (hu : Tendsto u φ (𝓝 y)) :
    Tendsto (fun i => cutForce p (r i) e (s i) (u i)) φ (𝓝 (cutForce p pde e t y)) := by
  refine (rank_restrict hr ((h.rhs_smooth he ht pde y).continuousAt.tendsto.comp
    (hs.prodMk_nhds hu))).congr' ?_
  exact Eventually.of_forall fun i => (Subrank.top _).cutForce _ _ _ _

theorem rank_jac {w : ι → ℝ × E} {v : ℝ × E} (hr : Tendsto r φ atTop)
    (ht : t ∈ stepInterval p e) (hs : Tendsto s φ (𝓝 t))
    (hm : ∀ᶠ i in φ, s i ∈ stepInterval p e)
    (hu : Tendsto u φ (𝓝 y)) (hw : Tendsto w φ (𝓝 v)) :
    Tendsto (fun i => rhsJac p (r i) e (s i) (u i) (w i)) φ (𝓝 (rhsJac p pde e t y v)) := by
  have h₁ := ((h.rhs_smooth he ht pde y).continuousAt_fderiv one_ne_zero).tendsto.comp
    (hs.prodMk_nhds hu)
  have hc : Continuous (fun z : ((ℝ × E) →L[ℝ] E) × (ℝ × E) => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (rank_restrict hr ((hc.tendsto _).comp (h₁.prodMk_nhds hw))).congr' ?_
  exact hm.mono fun i hi => (Subrank.top _).rhsJac h he hi _ _

end ForceJets


theorem PathLimit.force (hY : PathLimit p e φ A Y) (h : ForceJets p l K b C M)
    (he : e ∈ Ioc 0 p.b) (hr : Tendsto r φ atTop) :
    PathLimit p e φ (fun i t => cutForce p (r i) e t (A i t))
      (fun t => cutForce p pde e t (Y t)) := by
  intro t ht
  exact h.rank_force he (hr.comp tendsto_fst) ht
    (tendsto_snd.mono_right nhdsWithin_le_nhds) (hY _ ht)

theorem PathLimit.jac (hY : PathLimit p e φ A Y) (hZ : PathLimit p e φ B Z)
    (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (hr : Tendsto r φ atTop)
    (hs : Tendsto s φ (𝓝 τ)) :
    PathLimit p e φ (fun i t => rhsJac p (r i) e t (A i t) (s i,B i t))
      (fun t => rhsJac p pde e t (Y t) (τ,Z t)) := by
  intro t ht
  exact h.rank_jac he (hr.comp tendsto_fst) ht
    (tendsto_snd.mono_right nhdsWithin_le_nhds) (tendsto_snd.eventually self_mem_nhdsWithin)
    (hY _ ht) ((hs.comp tendsto_fst).prodMk_nhds (hZ _ ht))


end FoldManifolds
