module
public import Solution.Lag.Shift
public import Solution.Lag.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption of the slow feedback in the area estimate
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
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}

def feedbackSlope (A K T : ℝ) := 2*Real.exp (K*T)*K*(24*A)

theorem BranchPlan.feedback (h : BranchPlan h₀) (K T : ℝ) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), h.verticalCost R ≤ 1/2 ∧
      feedbackSlope h₀.A K T*h.verticalCost R ≤ 1 := by
  filter_upwards [tiny_mul (3*h.C) (show (0:ℝ) < 1/2 by norm_num),
    tiny_mul (feedbackSlope h₀.A K T*(3*h.C)) one_pos] with R hr hs
  rw [mul_assoc] at hs
  exact ⟨hr.le,hs.le⟩

theorem ClockFit.slow_feedback (m₀ : ClockFit h n R H e τ u Y)
    (m₁ : ClockFit h n R H e τ u Z)
    (hg : Diffusion ν τ u (slowPath Y - slowPath Z) g) (hν : ∀ j, 0 ≤ ν j)
    (hK : 0 ≤ N) (hD : 0 ≤ D₀) (hT : e*(u-τ) ≤ T)
    (hl : feedbackSlope h₀.A N T*h.verticalCost R ≤ 1)
    (hb : ∀ s ∈ Icc τ u, ‖g s‖ ≤ e*(D₀ + N*meanDistance Y Z s +
      N*‖(Y s).snd-(Z s).snd‖))
    (ht : t ∈ Icc τ u) :
    ‖(Y t).snd-(Z t).snd‖ ≤
      2*Real.exp (N*T)*(‖(Y τ).snd-(Z τ).snd‖+(T*D₀+N*(24*h₀.A*H))) := by
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr m₀.order) hg.cont.norm
  let D₁ := ‖(Y s).snd-(Z s).snd‖
  have hi (x) (hx : x ∈ Icc τ u) : ‖(Y x).snd-(Z x).snd‖ ≤ D₁ := hmax hx
  have ha (x) (hx : x ∈ Icc τ u) : e*(∫ y in τ..x, meanDistance Y Z y) ≤
      24*h₀.A*(H+h.verticalCost R*D₁) :=
    (m₀.restrict hx).area (m₁.restrict hx) (fun _ hy => hi _ (Icc_subset_Icc_right hx.2 hy))
  have hh := hg.with_area hν m₀.rate hK hD hT (m₀.cont.sub m₁.cont).abs hb ha hs
  change D₁ ≤ Real.exp (N*T)*(‖(Y τ).snd-(Z τ).snd‖+
    (T*D₀+N*(24*h₀.A*(H+h.verticalCost R*D₁)))) at hh
  unfold feedbackSlope at hl
  refine (hi _ ht).trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_right hl (show 0 ≤ D₁ from norm_nonneg _)]

end FoldManifolds
