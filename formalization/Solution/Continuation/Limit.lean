module
public import Solution.Continuation.Solve
public import Solution.Rank.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path space convergence of projected right hand sides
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
variable {d : ι → ℝ} {v w : StepPath p e} {W : ι → StepPath p e}

theorem PathLimit.pathOf (h : PathLimit p e φ A Y)
    (hc : ∀ᶠ i in φ, ContinuousOn (A i) (stepInterval p e))
    (hy : ContinuousOn Y (stepInterval p e)) :
    Tendsto (fun i => FoldManifolds.pathOf p e (A i)) φ (𝓝 (FoldManifolds.pathOf p e Y)) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform hy) ε hε,hc] with i hi hc' t
  rw [pathOf_apply hc',pathOf_apply hy]
  exact hi _ t.property

theorem pathLimit_of_pathOf (hc : ∀ᶠ i in φ, ContinuousOn (A i) (stepInterval p e))
    (hy : ContinuousOn Y (stepInterval p e))
    (h : Tendsto (fun i => pathOf p e (A i)) φ (𝓝 (pathOf p e Y))) :
    PathLimit p e φ A Y := by
  apply PathLimit.of_uniform hy
  intro ε hε
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff] at h
  filter_upwards [h ε hε,hc] with i hi hc' t ht
  have hx := (hi ⟨t,ht⟩).le
  rwa [pathOf_apply hc',pathOf_apply hy,dist_comm,dist_eq_norm] at hx

theorem rank_pathRhs (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hr : Tendsto r φ atTop) (hw : Tendsto W φ (𝓝 w)) :
    Tendsto (fun i => pathRhs p (r i) e (W i)) φ (𝓝 (pathRhs p pde e w)) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,← tendstoUniformlyOn_univ]
  refine continuous_convergence_uniform isCompact_univ (ContinuousMap.continuous _).continuousOn
    (fun t _ => ?_)
  simp only [h.pathRhs_apply he]
  have hs := (tendsto_snd (f := φ) (g := 𝓝[univ] t)).mono_right nhdsWithin_le_nhds
  exact h.rank_force he (hr.comp tendsto_fst) t.property (continuous_subtype_val.continuousAt.tendsto.comp hs)
    ((hw.comp tendsto_fst).eval hs)

theorem fluc.project_eq_restrict (hx : fluc pde x) (n : ℕ) :
    projectFluc n x = restrictPair n x := by
  have he := (hx.restrict n).project
  rw [projectFluc_apply,restrictPair_apply,pt_fst,pt_snd,P_idem,P_idem] at he
  exact he

theorem projectedPath_limit (hr : Tendsto r φ atTop) (hw : ∀ t, fluc pde (w t)) :
    Tendsto (fun i => projectedPath p e (r i) w) φ (𝓝 w) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,← tendstoUniformlyOn_univ]
  refine continuous_convergence_uniform isCompact_univ w.continuous.continuousOn (fun t _ => ?_)
  simp only [projectedPath_apply,fun t => (hw t).project_eq_restrict]
  exact rank_restrict (hr.comp tendsto_fst) ((w.continuous.continuousWithinAt).tendsto.comp tendsto_snd)

end FoldManifolds

