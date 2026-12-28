module
public import Solution.Curvature.Columns
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local surjectivity of endpoint evaluation using two low modes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

namespace RootDomain
variable (h : RootDomain p δ) (hg : EntranceData p pde k₀)
include h hg

theorem end_range : (h.endLinear k₀).range = ⊤ := by
  let A := h.endLinear k₀
  have hv (j) (hj : 0 < j) (hj' : j < 3) : (rootSlope p j,1) ∈ A.range := by
    have hp := mul_pos (waveWeight_pos p j) (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
    have hi := A.range.smul_mem (waveWeight p j*Real.sqrt 2)⁻¹
      (show A (modeLabel j) ∈ A.range from ⟨_,rfl⟩)
    rw [show A (modeLabel j) = _ from h.end_column hg hj hj',inv_smul_smul₀ hp.ne'] at hi
    exact hi
  have hm := hv 2 (by decide) (by decide)
  have ha := A.range.sub_mem (hv 1 (by decide) (by decide)) hm
  have he := sub_ne_zero.mpr (h.sections.slopes_ne h.length)
  have hu : ((1:ℝ),(0:ℝ)) ∈ A.range := by
    simpa [Prod.smul_mk,smul_eq_mul,he] using A.range.smul_mem (rootSlope p 1-rootSlope p 2)⁻¹ ha
  refine Submodule.eq_top_iff'.mpr fun ⟨a,b⟩ => ?_
  have hi := A.range.add_mem (A.range.smul_mem (a-b*rootSlope p 2) hu) (A.range.smul_mem b hm)
  simpa [Prod.smul_mk,smul_eq_mul] using hi

theorem end_open : Filter.map (h.endMap k₀) (𝓝 0) = 𝓝 (ub p,p.b) := by
  have hz : ‖clip 3 0‖ < 2*p.r := by rw [clip_zero,norm_zero]; linarith [h.radius]
  have hd := pairLift_smooth hg hz
  have hi : HasStrictFDerivAt (h.endMap k₀) (h.endLinear k₀) 0 :=
    by
      have hi := (hd.hasStrictFDerivAt (hd.differentiableAt one_ne_zero).hasFDerivAt
        one_ne_zero).comp (0:W) (clipCL 3).hasStrictFDerivAt
      rw [clip_zero] at hi
      exact (endValues h.order h.length).hasStrictFDerivAt.comp _ hi
  have he : h.endMap k₀ 0 = (ub p,p.b) := by
    rw [endMap,Function.comp_apply,Function.comp_apply,clip_zero,pairLift,Function.comp_apply,
      clip_zero,basePair,hg.zero,atBase_zero]
    exact Prod.ext (field_flat p _ _) (field_flat p _ _)
  rw [hi.map_nhds_eq_of_surj (h.end_range hg),he]

theorem find_curvature (ha : ¬ Affine p) (hr : 0 < r) :
    ∃ w₀ ∈ ballN 3 r,
      iteratedDeriv 2 (fun z => p.R.f
        (field p (baseField p k₀ w₀) (-p.L/2),z,0))
        (field p (atBase p w₀) (-p.L/2)) ≠ 0 := by
  have hi := image_mem_map (m := h.endMap k₀) (ball_mem_nhds (0:W) hr)
  rw [h.end_open hg] at hi
  obtain ⟨l,hl,hh⟩ := Metric.mem_nhds_iff.mp hi
  by_contra! hn
  refine ha ⟨l,hl,fun u v hu hv => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hh (show (u,v) ∈ ball (ub p,p.b) l by
    simpa [mem_ball,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs] using And.intro hu hv)
  rw [← show (h.endMap k₀ z).1 = u from congrArg Prod.fst hz',
    ← show (h.endMap k₀ z).2 = v from congrArg Prod.snd hz']
  rw [endMap,Function.comp_apply,Function.comp_apply,pairLift,Function.comp_apply,clip_pde]
  exact hn _ (clip_mem_ballN 3 (by rwa [mem_ball,dist_zero_right] at hz))

end RootDomain

end FoldManifolds
