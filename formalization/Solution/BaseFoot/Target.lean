module
public import Solution.BaseFoot.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matched labels for an unperturbed launch or a packet displacement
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

structure FootMatch (p : Data) (S : Family) (n m d : ℕ) (e a : ℝ) (P : Col)
    (u u₀ w₀ : W) : Prop where
  rank : m = n ∨ m = pde
  room : 1/(n:ℝ)^d ≤ p.r
  mem : ‖w₀‖ ≤ p.r/4
  base : MatchedLabels p n e u (foot p S e m w₀)
  target : MatchedLabels p n e u₀ (foot p S e m w₀)
  clock : 1/(n:ℝ)^d+‖u-foot p S e m w₀‖ ≤ expM p e (-(p.b/2))
  leaf : 1/(n:ℝ)^d+‖u₀-foot p S e m w₀‖ ≤
    expM p e (-(4*p.b))+pulseError p e a*(leastSize P*swingPrice p e)

theorem FootBudget.matching (h : FootBudget p l b C M N e D₀ a)
    (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀) (hρ : 0 < p.ρ)
    (hg : LaunchBase p e a (S.m e pde) u) (hu : ‖u‖ ≤ p.r/4)
    (hn : BandReady p n e a) (hm : m = n ∨ m = pde)
    (hw : ‖w₀‖ ≤ p.r/4) (hl : low p e u₀ = u₀)
    (hs : Split P) (ht : leastSize P ≤ expM p e (-p.b))
    (hx : ‖u₀-u‖ ≤ leastSize P*swingPrice p e)
    (hf : 1/(n:ℝ)^d+‖u₀-foot p S e m w₀‖ ≤
      expM p e (-(4*p.b))+pulseError p e a*(leastSize P*swingPrice p e)) :
    FootMatch p S n m d e a P u u₀ w₀ := by
  have h₁ := mul_le_mul_of_nonneg_right ht (swingPrice_pos p he.1).le
  have h₂ := mul_le_of_le_one_left (mul_nonneg hs.least_pos.le (swingPrice_pos p he.1).le) h.residual
  have h₃ := norm_sub_le_norm_sub_add_norm_sub u u₀ (foot p S e m w₀)
  rw [norm_sub_rev u u₀] at h₃
  have hc : 1/(n:ℝ)^d+‖u-foot p S e m w₀‖ ≤ expM p e (-(p.b/2)) := by
    linarith only [h.shift,h₃,hf,hx,h₁,h₂]
  have hy : ‖u₀‖ < p.r := by
    linarith only [hu,hg.radius,norm_le_norm_sub_add u₀ u,hx,h₁,h.shift,h.room,
      expM_pos p e (-(4*p.b))]
  have hv := hp.foot_lt he hg.radius hρ hw m
  exact ⟨hm,by linarith [h.room,hg.radius,norm_nonneg (u-foot p S e m w₀)],hw,
    ⟨hn.above,hg.mem.2,hv,hg.fixed,low_idem _ _ _⟩,
    ⟨hn.above,hy,hv,hl,low_idem _ _ _⟩,hc,hf⟩

end FoldManifolds

