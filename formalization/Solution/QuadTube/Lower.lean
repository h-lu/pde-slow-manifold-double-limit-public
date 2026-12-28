module
public import Solution.QuadTube.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower barrier for the fast mean, through either end of a closed interval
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

structure QuadStep (p : Data) (e R A : ℝ) : Prop extends QuadSpace p R A where
  he : e ∈ Ioc 0 p.b
  up : p.b+e+2*(p.b+e)^2+8*R^2 < A^2

theorem QuadSpace.step (h : QuadSpace p R A) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), QuadStep p e R A := by
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), p.b+e+2*(p.b+e)^2+8*R^2 < A^2 :=
    ((show Continuous (fun e : ℝ => p.b+e+2*(p.b+e)^2+8*R^2) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using h.square))).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT h.sections.1,ht] with e he h₁
  exact ⟨h,he,h₁⟩

structure QuadPrefix (p : Data) (n : ℕ) (e R A u : ℝ) (x z f : ℝ → X) : Prop where
  step : QuadStep p e R A
  stop : u ≤ last p e
  heat : Diffusion (μ p) (past p e) u x f
  src : ∀ t ∈ Icc (past p e) u, f t = QuadLoad p n (clock p e t) (x t) (z t)
  bound : ∀ t ∈ Icc (past p e) u, |x t 0| ≤ A ∧ ‖Q (x t)‖ ≤ 12*R
  slow : ∀ t ∈ Icc (past p e) u, z t 0 = 0 ∧ ‖z t‖ ≤ 2*R

namespace QuadPrefix
variable (g : QuadPrefix p n e R A u x z f)
include g

theorem mean_cont : ContinuousOn (fun t => x t 0) (Icc (past p e) u) :=
  (coeffCL 0).continuous.comp_continuousOn g.heat.cont

theorem mean_diff (ht : t ∈ Ioo (past p e) u) : HasDerivAt (fun t => x t 0) (f t 0) t := by
  simpa using g.heat.ode t ht 0

theorem lower (h₀ : -A < x (past p e) 0) (ht : t ∈ Icc (past p e) u) : -A < x t 0 := by
  apply neg_lt_neg_iff.mp
  refine strict_barrier g.mean_cont.neg (neg_lt_neg h₀) ?_ t ht
  intro s hs he
  have hi := Ioc_subset_Icc_self hs
  have hn : x s 0 = -A := neg_injective he
  have hpos : 0 < f s 0 := by
    rw [g.src s hi]
    apply g.step.toQuadSpace.upward _ _ _ hn (g.slow s hi).2 (g.slow s hi).1 g.step.up
    · rw [neg_mul]
      exact (abs_le.mp (clock_le p g.step.hh g.step.he (Icc_subset_Icc_right g.stop hi))).1
    · unfold clock
      linarith only [mul_le_mul_of_nonneg_left ((past_bounds p g.step.hh e).1.trans hi.1)
        g.step.he.1.le]
  have hh : Icc (past p e) u ∈ 𝓝[<] s := mem_of_superset (Ioc_mem_nhdsLT hs.1)
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
  have hd : ContinuousOn (fun r => f r 0) (Icc (past p e) u) :=
    (coeffCL 0).continuous.comp_continuousOn g.heat.load
  filter_upwards [Ioo_mem_nhdsLT hs.1,
    ((hd s hi).tendsto.mono_left (nhdsWithin_le_of_mem hh)).eventually
      (lt_mem_nhds hpos)] with r hr hr'
  exact ⟨_,(g.mean_diff ⟨hr.1,hr.2.trans_le hs.2⟩).neg,neg_lt_zero.mpr hr'⟩

end QuadPrefix

end FoldManifolds
