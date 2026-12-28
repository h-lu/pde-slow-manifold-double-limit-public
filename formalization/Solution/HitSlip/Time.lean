module
public import Solution.HitSlip.Slip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sufficient set of scalar inequalities for all the physical tests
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

theorem level_score (he : e ∈ Ioc 0 S.ε₀)
    (hb : HeatFamily (chosen p p.B R₀) l q.K b C M δ N e H S)
    (hn : J p e ≤ n) (hr : HighRank (chosen p p.B R₀) (d₀*2) V₁)
    (hw : ‖w₀‖ ≤ R₀/4) (hα : α ∈ Icc 0 p.ρ) (hs : e ≤ 4*j₀.a)
    (hd : 1/(n:ℝ)^d₀ ≤ R₀) (ha : a ∈ Ioc 0 (1/4))
    (hm : (2+3*lateMove (chosen p p.B R₀) l b C δ e)*a ≤ e^10)
    (hx : accurate (chosen p p.B R₀) l b C M N
      (inputDefect (chosen p p.B R₀) S d₀ e n w₀) e (Real.exp (S.C₀/e)) (V₁ e)
      a (hitMoment S e pde w₀ α))
    (hc : lateDistance (chosen p p.B R₀) l b C M N e (V₁ e) j₀.a
      (inputDefect (chosen p p.B R₀) S d₀ e n w₀) ≤ z.c*e*a^2) (i : Test) :
    discrepancy (hitFamily S) i e n α w₀ ≤ 480*e^9 := by
  have ht : 1 ≤ 4*j₀.a/e := (le_div_iff₀ he.1).mpr (by rwa [one_mul])
  have hu (m) := ht.trans (h.hit_age he hw hα m)
  exact hb.score h.passage he hn hr hd q.block.tests.sections.2.1 hw hα (hu _) (hu _) ha
    ((mul_le_mul_iff_right₀ (mul_pos z.positive he.1)).mp
      ((h.level_slip he hb hn hr hw hα).trans hc)) hm hx i

end FixedPaths

end FoldManifolds

