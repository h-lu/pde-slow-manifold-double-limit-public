module
public import Solution.RawWave.Finite
public import Solution.Raw.Conclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two independent obstructions for the prescribed entrance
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
variable {m₂ : Raw} {v₁ : D}


namespace RawSeries
variable (h : RawSeries j₀ R₀ δ M C S)
include h

theorem same_exit (he : e ∈ Ioc 0 S.ε₀)
    (hr : WaveReserve {p with r := R₀} q.l q.K q.b q.C q.M e 0 u T D₀ φ) :
    S.endA e = u := by
  let f := aMean ∘ rawPath (S.raw e pde) 0
  have h₁ : First f 0 (S.endA e) p.ρ := by
    refine (h.times _ he).2.hom.2.2.2.1.congr_on (fun v hv => ?_)
    rw [show f v = aMean (rawPath (S.raw e pde) 0 v) from rfl,
      (h.anchor he pde).2 _ hv,aMean,pt_fst,flat_apply,ite_eq_left rfl]
  have g : WaveLaunch {p with r := R₀} pde q.l q.K q.b q.C q.M e 0 T δ φ (q.κ pde) :=
    ⟨hr.toWaveWindow,h.stable.toRootDomain,(h.times _ he).1.data pde⟩
  refine h₁.unique (hr.exit.congr_on ?_)
  intro v hv
  have hx : v ∈ Icc 0 T := Icc_subset_Icc_right (by linarith [hr.later,hr.gap]) hv
  have hc := g.centered hx
  rw [hr.origin] at hc
  change aMean (rawPath (S.raw e pde) 0 v) = φ v
  rw [h.raw,freeRaw,raw_eq _ _ _ (show v ∈ launchSpan p e 0 from g.span hx)]
  change aMean (bare {p with r := R₀} pde e 0 (ai {p with r := R₀} e) (q.κ pde) 0 v + meanPath p e v) = _
  rw [hc,scalarLift,meanPath,pt_add,add_zero,aMean,pt_fst,flat_apply,ite_eq_left rfl]

theorem obstructions :
    ∀ᶠ e in 𝓝[>] (0:ℝ), NoLocalTube {p with r := R₀} S e ∧
      RawNonuniform {p with r := R₀} S e := by
  have g := q.domain.withRadius R₀
  obtain ⟨D,hD,hd⟩ := g.reserve h.stable.sections q.reaction
  filter_upwards [hd,Ioc_mem_nhdsGT h.size.1] with e he he'
  obtain ⟨φ,u,T,hr⟩ := he 0 ⟨(past_bounds _ g.order e).2.le,le_rfl⟩ (neg_nonpos.mpr (sq_nonneg _))
  have ht := (h.times _ he').1
  refine ⟨ht.no_local (hr.turn_at_entry h.stable (ht.data pde)) h.crit h.raw,h.nonuniform he' ?_⟩
  rw [h.raw,h.same_exit he' hr]
  exact hr.finite_turns h.stable ht.data

end RawSeries

end FoldManifolds
