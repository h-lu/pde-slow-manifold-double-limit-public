module
public import Solution.TurnGain.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of a bent model with the derivative at an actual observation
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

theorem HeatFamily.turn_close (h : HeatFamily p l K b C M δ N e H S)
    (h₀ : MatchedLabels p n e u u') (h₁ : MatchedLabels p n e u₀ u') (hm : m = n ∨ m = pde)
    (hr : HighRank p (d*2) U) (hd : 1/(n:ℝ)^d ≤ p.r)
    (ha : RotationBudget p l b C M N δ e E₀ a (U e) D₁) (hD : 0 ≤ pulseError p e D₁)
    (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e)) (hΔ : |s-t| ≤ a^2)
    (hp : HeatBasis p n e E₀ (S.A e) (S.crit n) s u P) (hl : Split P)
    (hq : HeatBasis p m e E₀ (S.A e) (S.crit m) t u' Q) (hq' : Beside (20*e^9) Q' Q)
    (hc : 1/(n:ℝ)^d+‖u-u'‖ ≤ expM p e (-(p.b/2)))
    (hf : 1/(n:ℝ)^d+‖u₀-u'‖ ≤ expM p e (-(4*p.b))+pulseError p e D₁*(leastSize P*swingPrice p e))
    (hT : u = u₀ ∨ Rotates p e s P (bentMap p n e (S.A e) (S.crit n) u u₀ s P)) :
    Beside e Q' (bentMap p n e (S.A e) (S.crit n) u u₀ s P) := by
  have hb := (h.data n).data
  have hi : s ∈ stepInterval p e :=
    ⟨(past_bounds p hb.force.order e).2.le.trans (zero_le_one.trans hs.1),hs.2.le⟩
  have hu : u ∈ ballN n (2*p.r) :=
    ⟨clip_low h₀.ge h₀.low,by linarith [h₀.left,hb.root.radius]⟩
  have ht' := turn_factor hp.ep hi (hT.imp_left (by rintro rfl; rw [bent_same]))
  refine turn_transfer hp.ep hq.mean
    (h.clock_error h₀ hm hr hd ha.toTurnWindow ht hs hΔ hp hq (ha.clock _ (by positivity) hc) u₀)
    (fun x => ?_) hq' ha.final
  exact (h.leaf_error hm hr hd ha.toTurnWindow ht hs hΔ hp hq h₁ x).trans
    (add_le_add_left (ha.bound hs.2.le hp.ep.1 (hb.same_nn _) hD hf
      ((h.data n).label_scale hu h₀.low h₀.ge hi hp x) (hl.label_scale p e x) (norm_nonneg _) (ht' x)) _)

end FoldManifolds

