module
public import Solution.HitSlip.Flight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform time error with the thermal tail of both physical inputs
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
namespace FixedPaths
variable (h : FixedPaths j₀ p.B R₀ S)
include h

theorem level_slip (he : e ∈ Ioc 0 S.ε₀)
    (hb : HeatFamily (chosen p p.B R₀) l q.K b C M δ N e H S)
    (hn : J p e ≤ n) (hr : HighRank (chosen p p.B R₀) (d₀*2) V₁)
    (hw : ‖w₀‖ ≤ R₀/4) (ha : α ∈ Icc 0 p.ρ) :
    z.c*e*|hitMoment S e n w₀ α-hitMoment S e pde w₀ α| ≤
      lateDistance (chosen p p.B R₀) l b C M N e (V₁ e) j₀.a
        (inputDefect (chosen p p.B R₀) S d₀ e n w₀) := by
  obtain ⟨u,hu⟩ := h.launch he hw n
  obtain ⟨v,hv⟩ := h.launch he hw pde
  have hs (m) := (h.physical he m).passage_time hw ha
  have ht (m) := h.hit_age he hw ha m
  have hi := hu.slip hv ⟨ht n,(hs n).1.2⟩ ⟨ht pde,(hs pde).1.2⟩
    ((hs n).2.trans (hs pde).2.symm)
  obtain ⟨_,_,_,_,hg⟩ := h.passage.local_graph
  have hh (m) := (h.physical he m).in_horizon (hg _ he m).1 hw ha
  exact hi.trans (hb.fields h.passage he hn hr q.block.tests.sections.2.1 hw
    (h.inputs e he).labels ⟨le_min (hh _).1 (hh _).1,
      (min_le_left _ _).trans (hh _).2⟩ (le_min (ht _) (ht _)))

end FixedPaths

end FoldManifolds

