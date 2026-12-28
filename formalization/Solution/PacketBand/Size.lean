module
public import Solution.PacketBand.Additive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of the full rank power in the weak response norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}
variable {H₀ : ℕ} {I I' : Fin (H₀+1)} {J₀ J₁ : Fin H₀}
variable {A₀ A₁ : Fin (J p e+1)} {B₀ B₁ : Fin (J p e)} {F₀ : Fin (J p e+1) → ℝ}

def pulsePrice (p : Data) (e : ℝ) :=
  (((J p e:ℝ)+1)*J p e)^2 * bandPrice p e
def pulseEnergy (p : Data) (n : ℕ) (e a : ℝ) (v : X) :=
  pulsePrice p e * bandPower p n * ‖v‖ / a
def weakPrice (p : Data) (e : ℝ) :=
  2*productScale p*(2*slowWidth p)*pulsePrice p e*(e⁻¹)

theorem pulsePrice_nn (p : Data) (e : ℝ) : 0 ≤ pulsePrice p e :=
  mul_nonneg (sq_nonneg _) (bandPrice_nn _ _)

namespace BandReady
variable (h : BandReady p n e a)
include h

theorem energy (v : X) (hc : unitWeights F₀) :
    ‖bandInput p n e a v F₀‖^2 ≤ pulseEnergy p n e a v := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.input_size v hc) 2).trans_eq ?_
  rw [← mul_assoc,mul_pow,Real.sq_sqrt (h.allowance v),pulseEnergy,pulsePrice,toneAllowance]
  ring

theorem power :
    (q p n)^(-p.h) * bandPower p n ≤ (n:ℝ)^2 := by
  have hn := h.nn
  rw [q,μ_pi _ h.width,bandPower,Real.rpow_add hn,Real.rpow_two,
    Real.rpow_mul hn.le,Real.rpow_two,← mul_assoc,Real.rpow_neg (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) ((inv_mul_le_iff₀
    (by positivity : 0 < (1+(n:ℝ)^2)^p.h)).mpr (by
      rw [mul_one]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one)
        (by linarith [h.box.hh])))

theorem weak (hv : P n w = 0) (hw : ‖w‖^2 ≤ pulseEnergy p n e a v) :
    packetCost p a (packetRate e n) w ≤ weakPrice p e * ‖v‖ := by
  have hw' := lower_tail_estimate p (s := -p.h) (by linarith [h.box.hh]) w n
  rw [hv,sub_zero,show (-p.h-p.h)/2 = -p.h by ring] at hw'
  have hd := h.rate
  have hn := h.nn
  have he := h.box.he.1
  have ha := h.positive
  have hq := Real.rpow_pos_of_pos (q_pos p n) (-p.h)
  have hi := mul_le_mul_of_nonneg_left hw hq.le
  rw [pulseEnergy] at hi
  have hh : (q p n)^(-p.h)*‖w‖^2 ≤ pulsePrice p e*(n:ℝ)^2*‖v‖/a := by
    refine hi.trans ?_
    calc
      _ = pulsePrice p e*((q p n)^(-p.h)*bandPower p n)*‖v‖/a := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.power (pulsePrice_nn _ _)) (norm_nonneg _)) ha.le
  rw [packetCost]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw' hd.le)
    (mul_nonneg h.box.lip (norm_nonneg _))) ?_
  calc
    _ = feedbackLip p a / packetRate e n * ((q p n)^(-p.h)*‖w‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (div_nonneg h.box.lip hd.le)).trans_eq (by
      unfold feedbackLip packetRate weakPrice
      field_simp)

end BandReady

end FoldManifolds

