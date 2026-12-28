module
public import Solution.BaseFoot.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The same reference image for the two unperturbed observations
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

theorem FootBudget.nominal (h : FootBudget p l b C M N e (U e) a)
    (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀) (hρ : 0 < p.ρ)
    (hf : HeatFamily p l K b C M δ N e H S)
    (hg : LaunchBase p e a (S.m e pde) u) (hR : R ∈ Ioc 0 (p.r/4))
    (hu : ‖u‖ ≤ R/4) (hn : BandReady p n e a) (hr : HighRank p (d*2) U)
    (hd : 1/(n:ℝ)^d ≤ expM p e (-(5*p.b)))
    (hs : Split P) (ht : leastSize P ≤ expM p e (-p.b)) :
    let w := baseInput (S.m e pde) u
    ‖w‖ ≤ R ∧ ∀ m, m = n ∨ m = pde → FootMatch p S n m d e a P u u w := by
  intro w
  have hw : ‖w‖ ≤ R := hg.input_bound.trans (by linarith [hR.1])
  have hw' := hw.trans hR.2
  have hb := (hf.data n).data
  have hl := mul_nonneg hs.least_pos.le (swingPrice_pos p he.1).le
  have h₀ : 0 ≤ 1/(n:ℝ)^d := by positivity
  refine ⟨hw,fun m hm => h.matching hp he hρ hg (by linarith [hR.2,hR.1]) hn hm hw'
    hg.fixed hs ht (by rwa [sub_self,norm_zero]) ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hn.error_nn hl))
  refine le_trans ?_ (h.rank _ h₀ hd)
  rw [add_mul,one_mul]
  apply add_le_add_right
  rcases hm with hm|hm <;> subst m
  · exact hf.entry_rank hp he hg hn.above hr hw'
  · unfold w
    rw [hp.low_entry he hb.force hg,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (hb.same_nn _)) h₀

end FoldManifolds

