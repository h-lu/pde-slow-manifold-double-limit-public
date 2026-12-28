module
public import Solution.HitAge.Nominal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of physical exit ages on the closed input ball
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

variable {D : Bounds}
namespace FixedPaired
variable (h : FixedPaired j₀ B₀ R₀ S)
include h

theorem nominal_age (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ w ∈ ballN n R₀,
      |e*(S.m e n).stop (par 0 w) - (S.crit n).T w| ≤ η := by
  obtain ⟨C,_,hm⟩ := h.pair
  have hi : Tendsto (fun e => C*delay p e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_delay q.domain.order).const_mul C
  obtain ⟨_,_,_,_,hs⟩ := h.passage.selection.1.2.2.2.2.2
  filter_upwards [hi.eventually (ge_mem_nhds hη),Ioc_mem_nhdsGT h.small] with e he h₁ n w hw
  obtain ⟨_,hl⟩ := h.passage.local_passage h₁ n
  exact ((hm e h₁ n w hw).duration hl hw ((hs n).2 _ hw).1 q.domain.entry).trans he

theorem exit_age (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ w : W, ‖w‖ ≤ R₀/4 →
      |e*flightEnd pde (S.m e pde) w - (S.crit pde).T w| ≤ η := by
  filter_upwards [h.nominal_age (half_pos hη),h.adjustment (half_pos hη)] with e he h₁ w hw
  have hi := he pde w ⟨clip_pde _,by linarith [h.radius.1]⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (h₁ w hw) hi).trans_eq (add_halves η))

end FixedPaired

theorem FixedPaths.hit_exit (h : FixedPaths j₀ B₀ R₀ S) (he : e ∈ Ioc 0 S.ε₀)
    (hw : ‖w₀‖ ≤ R₀/4) (n) :
    hitMoment S e n w₀ p.ρ = flightEnd n (S.m e n) w₀ := by
  obtain ⟨_,hf⟩ := h.launch he hw n
  obtain ⟨ht,ha⟩ := (h.physical he n).passage_time hw
    (show p.ρ ∈ Icc 0 p.ρ from right_mem_Icc.mpr q.block.tests.sections.2.1.le)
  exact hf.hit_unique j₀.negative (Ioc_subset_Icc_self ht) (right_mem_Icc.mpr hf.first.1)
    (q.block.tests.sections.2.1.le.trans_eq ha.symm) (ha.trans hf.first.2.1.symm)

end FoldManifolds

