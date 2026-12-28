module
public import Solution.TurnTime.Slip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time displacement in the scale of the motion estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

namespace FixedPaths
variable (h : FixedPaths j₀ p.B R₀ S)
    (he : e ∈ Ioc 0 S.ε₀)
    (hb : HeatFamily (chosen p p.B R₀) l q.K b C M δ N e H S)
    (hr : HighRank (chosen p p.B R₀) (d*2) U)
    (hf : FootMatch (chosen p p.B R₀) S n m d e a P u u₀ w₀)
include h he hb hr hf

theorem end_time
    (ha : MarginCosts (chosen p p.B R₀) l b C M N δ e (Real.exp (S.C₀/e)) (U e) 0 σ j₀.a z.c)
    (hs : σ ≤ p.b/20) (ht : e ≤ 4*j₀.a) :
    1 ≤ hitMoment S e m w₀ p.ρ ∧
    |(S.m e n).τ u-hitMoment S e m w₀ p.ρ| ≤ expM p e (-σ)^2 := by
  refine ⟨(one_le_div he.1).mpr ht |>.trans
    (h.hit_age he hf.mem (right_mem_Icc.mpr q.block.tests.sections.2.1.le) m),?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos z.positive he.1)
  refine (h.end_slip he hb hr hf).trans
    (ha.displacement h.radius.1.le (by positivity) (hf.clock.trans (expM_mono _ _ ?_)))
  change -(p.b/2) ≤ -0-9*σ
  linarith [q.domain.entry]

end FixedPaths

end FoldManifolds

