module
public import Solution.SwingCost.Turn
public import Solution.LiftBounds.Score
public import Solution.Rotation.Perturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling the low label in the two scales needed for a turn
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

theorem HeatBasis.pulse_width (h : HeatBasis p n e E₀ A κ t u P) (v₄ : D) :
    ‖rootCol p n e A κ t u (low p e v₄.snd)‖ ≤ unitPrice e E₀ * ‖P v₄‖ := by
  refine (le_add_of_nonneg_right (norm_nonneg (v₄.snd-low p e v₄.snd))).trans ?_
  change widthSum p n e A κ t u v₄.snd ≤ _
  have he := h.ep.1
  have ht := h.mean v₄
  have h₁ : ‖P (par 0 v₄.snd)‖ ≤ ‖P v₄‖ + |v₄.fst| *(E₀+1) := by
    have hd : P (par 0 v₄.snd) = P v₄ - v₄.fst • P (par 1 0) := by
      conv_rhs => lhs; rw [par_split v₄,map_add,map_smul]
      rw [add_sub_cancel_left]
    rw [hd]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.speed (abs_nonneg _)
  apply le_of_mul_le_mul_left _ he
  have hi : e*(unitPrice e E₀ * ‖P v₄‖) = 12*(E₀+2)*‖P v₄‖ := by
    unfold unitPrice
    rw [← mul_assoc,← mul_assoc e,mul_assoc e _ e⁻¹,mul_left_comm e,mul_inv_cancel₀ he.ne',mul_one]
  rw [hi]
  have hE := h.price
  have h₂ := mul_le_mul_of_nonneg_left ((h.angle v₄.snd).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))) he.le
  have h₃ := mul_le_mul_of_nonneg_right ht (show 0 ≤ E₀+1 by linarith)
  have h₄ := mul_le_of_le_one_left (norm_nonneg (P v₄)) h.ep.2
  linarith only [h₂,h₃,h₄,norm_nonneg (P v₄),mul_le_mul_of_nonneg_right hE (norm_nonneg (P v₄))]

theorem Split.label_scale (hs : Split P) (p : Data) (e : ℝ) (x : D) :
    leastSize P * ‖low p e x.snd‖ ≤ ‖P x‖ := by
  unfold leastSize
  rw [inv_mul_le_iff₀ hs.inverse_pos]
  exact ((norm_clip_le _ _).trans (WithLp.norm_snd_le _ _)).trans (hs.dagger_lower x)

theorem AtRoot.label_scale (h : AtRoot p l n K b C M δ N e H A κ g)
    (hu : u ∈ ballN n (2*p.r)) (hl : low p e u = u) (hn : J p e ≤ n)
    (ht : t ∈ stepInterval p e) (hb : HeatBasis p n e E₀ A κ t u P) (x : D) :
    ‖low p e x.snd‖ ≤ thermalFactor p (forceLip p l b C) e t * unitPrice e E₀ * ‖P x‖ := by
  have hv := low_idem p e x.snd
  rw [mul_assoc]
  exact (h.inverse hu hl (clip_low hn hv) hv ht).trans
    (mul_le_mul_of_nonneg_left (hb.pulse_width x) (thermalFactor_pos ..).le)

end FoldManifolds

