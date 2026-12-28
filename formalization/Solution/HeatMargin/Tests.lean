module
public import Solution.HeatMargin.All
public import Solution.Tangent.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sum of the two worst errors converges uniformly over all levels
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

variable {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

theorem Joint.tests (h : Joint ε ν₀) (ρ : ℝ)
    (hb : ∀ᶠ j in atTop, ∀ w : W, ‖w‖ ≤ R → ∀ α ∈ Icc 0 ρ, ∀ i,
      discrepancy S i (ε j) (ν₀ j) α w ≤ 480*(ε j)^9) :
    Tendsto (fun j => sSup ((fun α => FoldManifolds.Z S .gap (ε j) (ν₀ j) α R +
      FoldManifolds.Z S .relative (ε j) (ν₀ j) α R) '' Icc 0 ρ)) atTop (𝓝 0) := by
  have hi := ((tendsto_nhdsWithin_iff.mp h.2.1).1.pow 9).const_mul (960:ℝ)
  rw [zero_pow (by decide : 9 ≠ 0),mul_zero] at hi
  refine squeeze_zero' (Eventually.of_forall fun j => ?_) ?_ hi
  · apply Real.sSup_nonneg
    rintro _ ⟨α,_,rfl⟩
    exact add_nonneg (Z_nonneg _ _ _ _ _ _) (Z_nonneg _ _ _ _ _ _)
  filter_upwards [hb] with j hj
  have he := (h.1 j).1
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨α,ha,rfl⟩
  have hg (i : Test) : FoldManifolds.Z S i (ε j) (ν₀ j) α R ≤ 480*(ε j)^9 :=
    worst_le (by positivity) fun w hw => hj w (mem_closedBall_zero_iff.mp hw) α ha i
  exact (add_le_add (hg _) (hg _)).trans_eq (by ring)

theorem FixedSelection.sufficient (hf : FixedSelection q R₀ S)
    (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hx : SmoothBox {p with r := R₀} q.l q.K q.b q.C)
    (h : FixedPaired j₀ p.B R₀ (S.narrow E₀)) :
    Sufficient {p with r := R₀} (hitFamily (S.narrow E₀)) := by
  have g := q.domain.resize R₀
  obtain ⟨D,hD,ht⟩ := h.passage.selection.1.theta_quadratic q.block.tests.sections
    g.order g.length g.alg h.radius.1
  obtain ⟨δ,N,hd,hm⟩ := hf.heat hB
  refine ⟨D,hD,fun R hR => ⟨(ht R hR).2,fun ε ν₀ hj hs => hj.tests _ ?_⟩⟩
  exact h.heat_score hπ hB hd.toRootDomain hx
    (hm.mono fun e he => he.imp fun _ HH => HH.narrow E₀) hR.2
    (g.entry.le.trans (ht R hR).1) hj hs

end FoldManifolds
