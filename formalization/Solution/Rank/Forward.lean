module
public import Solution.Rank.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of nonlinear and variational evolutions at fixed parameter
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

variable {G G' : ι → Path} {F : Path}

theorem PathLimit.error (h : PathLimit p e φ A Y) (hc : ContinuousOn Y (stepInterval p e))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in φ, ∀ t ∈ stepInterval p e, ‖A i t - Y t‖ ≤ ε := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (h.uniform hc) ε hε
  filter_upwards [hu] with i hi t ht
  rw [← dist_eq_norm,dist_comm]
  exact (hi t ht).le

theorem evolution_limit (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hY : Evolution p pde e (past p e) (last p e) Y F)
    (hA : ∀ᶠ i in φ, Evolution p pde e (past p e) (last p e) (A i) (G i))
    (h₀ : Tendsto (fun i => A i (past p e)) φ (𝓝 (Y (past p e))))
    (hg : PathLimit p e φ G' F)
    (hl : ∀ᶠ i in φ, ∀ t ∈ stepInterval p e,
      ‖G i t - G' i t‖ ≤ forceLip p l b C * ‖A i t - Y t‖) :
    PathLimit p e φ A Y := by
  refine PathLimit.of_estimate hY.2.1 (C := flowCost p l b C e * (1+stepLength p e)) ?_
  intro ε hε
  filter_upwards [hA,hl,hg.error hY.2.2.1 hε,Metric.tendsto_nhds.mp h₀ ε hε]
    with i hi h₁ h₂ h₃ t ht
  rw [dist_eq_norm] at h₃
  have hf (r : ℝ) (hr : r ∈ stepInterval p e) :
      ‖(G i-F) r‖ ≤ ε + forceLip p l b C*‖(A i-Y) r‖ := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (G' i r) _).trans
      ((add_le_add (h₁ _ hr) (h₂ _ hr)).trans_eq (add_comm _ _))
  have hs := (hi.difference hY).stability he.1.le h.lip_nonneg hε.le hf ht
  have hp := h.stepLength_pos he
  refine hs.trans (le_trans (mul_le_mul (h.le_cost ht)
    (add_le_add h₃.le (le_refl (stepLength p e*ε)))
    (add_nonneg (norm_nonneg _) (mul_nonneg hp.le hε.le)) (flowCost_pos _ _ _ _ _).le) ?_)
  exact le_of_eq (by ring)

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (hr : Tendsto r φ atTop)
include h he hr

theorem forward_limit_rank (hY : Extended p pde e (past p e) (last p e) Y)
    (hA : ∀ᶠ i in φ, Extended p (r i) e (past p e) (last p e) (A i))
    (h₀ : Tendsto (fun i => A i (past p e)) φ (𝓝 (Y (past p e)))) :
    PathLimit p e φ A Y := by
  refine evolution_limit h he hY.evolution (G := fun i t => cutForce p (r i) e t (A i t))
    (hA.mono fun _ hi => hi.evolution.full) h₀
    ((PathLimit.const hY.continuous).force h he hr) ?_
  refine Eventually.of_forall fun i t ht => ?_
  have hu := h.lipschitz he ht (s := p.h) ⟨by linarith [h.order],le_rfl⟩
    (r i) (A i t) (Y t)
  rwa [obs_self,obs_self] at hu

theorem variation_limit_rank (hY : PathLimit p e φ A Y)
    (hZ : VarPath p pde e Y τ Z)
    (hB : ∀ᶠ i in φ, VarPath p (r i) e (A i) (s i) (B i))
    (h₀ : Tendsto (fun i => B i (past p e)) φ (𝓝 (Z (past p e))))
    (hs : Tendsto s φ (𝓝 τ)) : PathLimit p e φ B Z := by
  refine evolution_limit h he hZ
    (G := fun i t => rhsJac p (r i) e t (A i t) (s i,B i t)) hB h₀
    (hY.jac (PathLimit.const hZ.cont) h he hr hs) ?_
  refine Eventually.of_forall fun i t ht => ?_
  rw [← map_sub,Prod.mk_sub_mk,sub_self]
  exact h.lipschitz_field he ht _ _ _

end ForceJets

end FoldManifolds

