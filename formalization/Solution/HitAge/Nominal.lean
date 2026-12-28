module
public import Solution.HitAge.Initial
public import Solution.FixedPath.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effect of the physical change of coordinates on the slow duration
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

theorem FixedPaths.adjusted_end (h : FixedPaths j₀ B₀ R₀ S)
    (he : e ∈ Ioc 0 S.ε₀) (hw : ‖w₀‖ ≤ R₀/4)
    (hp : LocalPassage (chosen p B₀ R₀) pde e c (S.m e pde))
    (hg : EntryGraph (chosen p B₀ R₀) pde e C (S.crit pde) (S.m e pde))
    (hd : CloseInputs z j₀.a j₀.r j₀.c j₀.H (2*C*e)) :
    |e*flightEnd pde (S.m e pde) w₀ - e*(S.m e pde).stop (par 0 w₀)| ≤
      offsetGain z j₀.c j₀.H*(2*C*e) := by
  have hw' : w₀ ∈ ballN pde R₀ := ⟨clip_pde _,by linarith [h.radius.1]⟩
  obtain ⟨u,hu⟩ := h.launch he hw pde
  obtain ⟨u',hu'⟩ := (h.paths e he pde).arcs _ hw'
  have hi : FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e pde pde _ _ _ _ _ _ p.h (2*C*e) :=
    ⟨hu',hu,hu'.toMovingFields,hu.toMovingFields,.refl pde,⟨by linarith [q.domain.order],le_rfl⟩,
      by rw [obs_self,norm_sub_rev]; exact h.shift he hw hp hg,Or.inl rfl⟩
  rw [← mul_sub]
  exact (hi.level j₀.stage (h.paths _ he pde).small hd j₀.negative (right_mem_Icc.mpr hu'.first.1)
    (right_mem_Icc.mpr hu.first.1) (q.block.tests.sections.2.1.le.trans_eq hu'.first.2.1.symm)
    (hu'.first.2.1.trans hu.first.2.1.symm)).2

theorem FixedPaths.adjustment (h : FixedPaths j₀ B₀ R₀ S) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ w : W, ‖w‖ ≤ R₀/4 →
      |e*flightEnd pde (S.m e pde) w - e*(S.m e pde).stop (par 0 w)| ≤ η := by
  obtain ⟨D₀,hD,hd⟩ := j₀.stage.local_bound
  obtain ⟨c,_,C,hC,hg⟩ := h.passage.local_graph
  have hv : Tendsto (fun e : ℝ => 2*C*e) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ht.const_mul (2*C)
  have hu : Tendsto (fun e : ℝ => offsetGain z j₀.c j₀.H*(2*C*e)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hv.const_mul (offsetGain z j₀.c j₀.H)
  filter_upwards [Ioc_mem_nhdsGT h.small,hv.eventually (ge_mem_nhds hD),
    hu.eventually (ge_mem_nhds hη)] with e he h₁ h₂ w hw
  have hm := hg e he pde
  exact (h.adjusted_end he hw hm.1 hm.2 (hd _ ⟨mul_pos (by positivity) he.1,h₁⟩)).trans h₂

end FoldManifolds
