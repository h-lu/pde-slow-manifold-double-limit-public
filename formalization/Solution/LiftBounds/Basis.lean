module
public import Solution.PulseMove.Travel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The starting differential with all high slow axes restored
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

def widthSum (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical)
    (t : ℝ) (u v : W) :=
  ‖rootCol p n e A κ t u (low p e v)‖ + ‖v-low p e v‖

structure HeatBasis (p : Data) (n : ℕ) (e E₀ : ℝ) (A : ℝ → ℝ) (κ : Critical)
    (t : ℝ) (u : W) (P : Col) : Prop where
  ep : e ∈ Ioc 0 1
  price : 1 ≤ E₀
  mean : ∀ w : D, e*|w.fst| ≤ ‖P w‖
  speed : ‖P (par 1 0)‖ ≤ E₀+1
  time : P (par 1 0) = rootTime p n e A κ u t + pt 0 (flat (-e))
  leaf : ∀ v, P (par 0 v) = rootCol p n e A κ t u (low p e v) + slowAxis (v-low p e v)
  angle : ∀ v, widthSum p n e A κ t u v ≤ 5*‖P (par 0 v)‖

def Beside (η : ℝ) (Q P : Col) := ∀ x, ‖Q x-P x‖ ≤ η*‖P x‖

namespace HeatBasis
variable (h : HeatBasis p n e E₀ A κ t u P)
include h

theorem close (ht : ‖Q (par 1 0) - P (par 1 0)‖ ≤ e^10)
    (hl : ∀ v, E₀ * ‖Q (par 0 v)-P (par 0 v)‖ ≤
      e^10*widthSum p n e A κ t u v) : Beside (20*e^9) Q P := by
  let D₀ := (1/5:ℝ) • (Q-P)
  have hv (x : D) : ‖D₀ x‖ = 1/5*‖Q x-P x‖ := by
    rw [show D₀ x = (1/5:ℝ) • (Q x-P x) from rfl,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have hu : ‖D₀ (par 1 0)‖ ≤ e^10 := by rw [hv]; linarith [norm_nonneg (Q (par 1 0)-P (par 1 0))]
  intro x
  have he := h.ep.1
  have hx : E₀ * ‖D₀ (par 0 x.snd)‖ ≤ e^10*‖P (par 0 x.snd)‖ := by
    rw [hv]
    linarith only [hl x.snd,mul_le_mul_of_nonneg_left (h.angle x.snd) (by positivity : 0 ≤ e^10)]
  have hh := combine_columns x h.ep h.price (h.mean _) h.speed hu hx
  rw [hv] at hh
  linarith only [hh]

end HeatBasis

end FoldManifolds

