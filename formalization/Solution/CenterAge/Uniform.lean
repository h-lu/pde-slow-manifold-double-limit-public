module
public import Solution.CenterAge.Local
public import Solution.HitAge.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The optimizing interior point has a fixed excess of slow age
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

theorem FixedPaired.older_center (h : FixedPaired j₀ B₀ R₀ S) (hf : FlatPair p.R)
    (hπ : p.L = Real.pi) (hR : 0 < R) (hr : R < R₀)
    (hs : entryLoss p*R ≤ 1/24) :
    ∃ D₀ > 0, ∃ η ∈ Ioc 0 (R/8), ∀ᶠ e in 𝓝[>] (0:ℝ),
    ∀ {n m : ℕ} {a H u : ℝ},
      CenterChart (chosen p B₀ R₀) l n m K b C M δ N e a H u R A (S.A e) (S.crit n) (S.m e n) →
      CenterCosts (chosen p B₀ R₀) e a R η →
      ∃ w, Located (chosen p B₀ R₀) l n m K b C M δ N e a H u R A (S.A e) (S.crit n)
        (S.m e n) w ∧ p.b+D₀ ≤ e*(S.m e n).τ w := by
  obtain ⟨α,hα,η,hη,D,hD,h₁⟩ := h.passage.selection.1.localized_delay hf
    q.domain.order hπ q.block.tests.sections.1 hR
  refine ⟨D/2,half_pos hD,η,hη,?_⟩
  filter_upwards [h₁,h.nominal_age (half_pos hD)] with e he ht n m a H u g hc
  have h₂ : ‖α • axis 0‖ ≤ R/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hα.1,norm_axis,mul_one]
    exact hα.2
  obtain ⟨w,hw,ha⟩ := g.locate hs hc h₂ (first_retained g.cut.index α) hη
  have hm : w ∈ ballN n R₀ := ⟨clip_low g.rank hw.site.1,hw.site.2.trans_lt hr⟩
  have h₃ : p.b+D ≤ (S.crit n).T w := he m g.cut n w hm hw.site.2 ha
  have h₄ := ht n w hm
  rw [(g.passage.at_low hm hw.site.1).2] at h₄
  exact ⟨w,hw,by linarith [(abs_le.mp h₄).1]⟩

end FoldManifolds
