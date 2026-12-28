module
public import Solution.Singular.Arcs
public import Solution.Point.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice of the comparison scales before shrinking the chart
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

structure ComparisonPlan (j₀ : PathBounds z) where
  δ : ℝ
  H : ℝ
  D : ℝ
  c : ℝ
  R : ℝ
  local_gain : StripGain p q.l q.b q.C δ H
  modulus : RootModulus p q.K q.b δ D
  small : j₀.D₀ ∈ Ioc 0 δ
  near : (q.branch.launchSlope+q.block.C+1)*(j₀.D₀+j₀.D₀) ≤ δ
  lag : LagRoom q R c
  sweep : SweepRoom q j₀.D₀ j₀.a j₀.r R c

theorem Corridor.comparison_plan (z : Corridor q) :
    ∃ j₀ : PathBounds z, Nonempty (ComparisonPlan j₀) := by
  obtain ⟨H,hH⟩ := q.block.tests.sections.strip_gain q.l q.b q.C
  obtain ⟨D,hD⟩ := q.domain.root_modulus q.block.tests.sections
  obtain ⟨δ,hs,hδ⟩ := (hH.and hD).exists
  obtain ⟨R,c,hh⟩ := q.lag_room
  let P := fun D₀ a r => D₀ ∈ Ioc 0 δ ∧
    (q.branch.launchSlope+q.block.C+1)*(D₀+D₀) ≤ δ ∧ SweepRoom q D₀ a r R c
  have hp : ∀ᶠ D₀ in 𝓝[>] (0:ℝ), ∀ a > 0, 8*a < p.b/4 →
      ∀ᶠ r in 𝓝[>] (0:ℝ), P D₀ a r := by
    filter_upwards [Ioc_mem_nhdsGT hδ.gap,tiny_mul (2*(q.branch.launchSlope+q.block.C+1)) hδ.gap,
      Ioo_mem_nhdsGT (neg_pos.mpr q.block.tests.sections.negative)] with D₀ h₀ h₁ h₂ a ha _
    filter_upwards [q.sweep_room hh.toSignedRange h₂.2 ha] with r hr
    exact ⟨h₀,by linarith only [h₁],hr⟩
  obtain ⟨j₀,h₀,h₁,h₂⟩ := z.path_bounds hp
  exact ⟨j₀,⟨δ,H,D,c,R,hs,hδ,h₀,h₁,hh,h₂⟩⟩

namespace ComparisonPlan
variable (j₁ : ComparisonPlan j₀)

def price (C : ℝ) := earlyGain p q.l q.b q.C j₁.D j₁.H * (C+1)

def tube (R₀ : ℝ) := ∀ n, ∀ w ∈ ballN n R₀,
  RegularBranch q n j₀.a j₁.R w ((q.κ n).T w) (incoming (q.κ n) w) ∧
  ∀ t ∈ Icc 0 ((q.κ n).T w), ‖labelPath (incoming (q.κ n) w) t‖ < j₀.D₀

theorem tubes : ∀ᶠ R₀ in 𝓝[>] (0:ℝ), j₁.tube R₀ := by
  filter_upwards [q.regular_branches j₀.age j₀.band j₁.lag.radius j₁.lag.half,
    q.small_profile j₁.small.1] with R₀ hR hS n w hw using ⟨hR _ _ hw,hS _ _ hw⟩

theorem price_pos (hC : 0 < C) : 0 < j₁.price C :=
  mul_pos ((q.domain.prices q.block.tests.sections (e := 1) ⟨one_pos,le_rfl⟩
    j₁.modulus.positive).positive_gain j₁.local_gain.coupled.cpos) (add_pos hC one_pos)

theorem small_times (C : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), SweepTime q j₀.a j₁.c e ∧
    j₁.price C*delay p e ≤ z.c*j₀.a := by
  filter_upwards [q.sweep_time j₀.age j₁.c,((tendsto_delay q.domain.order).const_mul
    (j₁.price C)).eventually (eventually_le_nhds
      (by simpa using mul_pos z.positive j₀.age))] with e he hh using ⟨he,hh⟩

end ComparisonPlan

theorem Flight.early_age (m : Flight z a r D₀ ι e n Y t u) : 8*a ≤ D₀ := by
  have he := m.rate
  have hv : 0 ≤ 8*a/e := div_nonneg (by linarith [m.age]) he.le
  have hx := (WithLp.norm_snd_le _ _).trans (m.first_band _ (right_mem_Icc.mpr hv))
  have hh := (coord_le _ 0).trans hx
  have hc := m.clock (8*a/e) ⟨hv,m.left.le.trans m.exit.2.le⟩
  rw [bMean,clock,mul_div_cancel₀ _ he.ne'] at hc
  rw [slow_sub,flatPair,pt_snd,lp.coeFn_sub,Pi.sub_apply,hc,flat_apply,ite_eq_left rfl] at hh
  linarith only [(abs_le.mp hh).1]

end FoldManifolds

