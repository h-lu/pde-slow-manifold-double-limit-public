module
public import Solution.CenterMap.Return
public import Solution.Tangent.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness of the closed ball of starting labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

theorem coreBall_compact (p : Data) (e R : ℝ) : IsCompact (coreBall p e R) := by
  let V := (activeCL (J p e)).toLinearMap.range
  have : FiniteDimensional ℝ V := active_range_finite (J_pos p e)
  have : ProperSpace V := FiniteDimensional.proper_real V
  let F := fun v : V => labelCL v.val
  have hf : Continuous F := labelCL.continuous.comp continuous_subtype_val
  have he : coreBall p e R = F '' closedBall 0 R := by
    ext c
    constructor
    · intro hc
      have he : activeCL (J p e) (par 0 c) = par 0 c := by
        rw [active_apply,par_fst,par_snd,show clip (J p e) c = c from hc.1]
      refine ⟨⟨_,⟨par 0 c,he⟩⟩,?_,rfl⟩
      rw [mem_closedBall_zero_iff]
      change ‖par 0 c‖ ≤ R
      rw [par_norm]
      exact hc.2
    · rintro ⟨⟨x,y,hy⟩,hx,rfl⟩
      rw [mem_closedBall_zero_iff] at hx
      change low p e x.snd = x.snd ∧ ‖x.snd‖ ≤ R
      refine ⟨?_,(WithLp.norm_snd_le _ _).trans hx⟩
      change activeCL (J p e) y = x at hy
      rw [← hy,active_apply,par_snd,low,clip_idem]
  rw [he]
  exact (isCompact_closedBall _ _).image hf

def centerCost (p : Data) (n m : ℕ) (e : ℝ) (m₀ : Frame) (w : W) (c : W) :=
  e^2*duration n m₀.τ c + ‖recalled p n m e m₀ c - ext w‖^2

theorem CenterChart.minimize (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
    (w : W) : ∃ c ∈ coreBall p e R, IsMinOn (centerCost p n m e m₀ w) (coreBall p e R) c := by
  apply (coreBall_compact _ _ _).exists_isMinOn
  · exact ⟨0,by simp [coreBall,low,g.quad.posR.le]⟩
  intro c hc
  exact ((continuousAt_const.mul (g.duration_diff hc).continuousAt).add
    (((g.recalled_cont hc).sub continuousAt_const).norm.pow 2)).continuousWithinAt

end FoldManifolds

