module
public import Solution.HitAge.Endpoint
public import Solution.FixedPath.Times
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform distance from the inverse entrance to the nominal chart trajectory
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

variable {d₀ : ℕ} {V₁ : ℝ → ℝ} {i : Test} {E₁ E₂ : ℝ} {w₂ : W}

theorem Physical.start_distance (h : Physical p pde (hitFrame m₀))
    (hp : LocalPassage p pde e c m₀) (hg : EntryGraph p pde e C k₀ m₀)
    (hw : ‖w₀‖ ≤ p.r/4) (hr : 0 < p.r) (hρ : 0 < p.ρ)
    (he : k₀.red w₀ 0 = atBase p w₀) :
    ‖launchPath pde m₀ w₀ 0 - incoming k₀ w₀ 0‖ ≤ C*e := by
  have hi : w₀ ∈ ballN pde (p.r/2) := ⟨clip_pde _,by linarith⟩
  have hl := (hg.2.2.2.2.2.2 _ hi).1
  rw [h.launch hp hw hρ,clip_pde,incoming,he,pt_sub,sub_self]
  refine (norm_pt_le _ _).trans ?_
  rw [norm_zero,add_zero]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hl

theorem FixedPaths.shift (h : FixedPaths j₀ B₀ R₀ S)
    (he : e ∈ Ioc 0 S.ε₀) (hw : ‖w₀‖ ≤ R₀/4)
    (hp : LocalPassage (chosen p B₀ R₀) pde e c (S.m e pde))
    (hg : EntryGraph (chosen p B₀ R₀) pde e C (S.crit pde) (S.m e pde)) :
    ‖launchPath pde (S.m e pde) w₀ 0 - entranceOrbit (S.m e pde) w₀ 0‖ ≤ 2*C*e := by
  have hw' : w₀ ∈ ballN pde R₀ := ⟨clip_pde _,by linarith [h.radius.1]⟩
  obtain ⟨u,hf⟩ := (h.paths e he pde).arcs _ hw'
  have hv := hf.clock _ (left_mem_Icc.mpr (hf.positive_start.le.trans hf.in_range))
  rw [hp.start_value hw',clock,mul_zero,sub_zero] at hv
  obtain ⟨_,_,_,_,hs⟩ := h.passage.selection.1.2.2.2.2.2
  have hi := ((hs pde).2 _ hw').1.2.2.1
  have h₁ := (h.physical he pde).start_distance hp hg hw h.radius.1 q.block.tests.sections.2.1 hi
  have h₂ := hg.start_distance hw' hv hi
  rw [hp.start_value hw']
  have hm := norm_sub_le_of_le h₁ h₂
  rw [sub_sub_sub_cancel_right] at hm
  exact hm.trans_eq (by ring)

end FoldManifolds
