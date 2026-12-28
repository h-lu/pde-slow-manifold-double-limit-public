module
public import Solution.PacketBand.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact power of the omitted rank in the input cost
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

def carrierCap (p : Data) (e : ℝ) := (bandCap (J p e):ℝ)
def bandPrice (p : Data) (e : ℝ) :=
  16*(1+carrierCap p e^2)^p.h * carrierCap p e^2
def bandPower (p : Data) (n : ℕ) := (n:ℝ)^(2*p.h+2)
def toneAllowance (p : Data) (n : ℕ) (e a : ℝ) (v : X) :=
  bandPrice p e * bandPower p n * ‖v‖ / a

theorem bandPrice_nn (p : Data) (e : ℝ) : 0 ≤ bandPrice p e := by
  unfold bandPrice
  positivity

theorem bandPower_nn (p : Data) (n : ℕ) : 0 ≤ bandPower p n := by unfold bandPower; positivity

namespace BandReady
variable (h : BandReady p n e a)
include h

theorem price_bound (hk : k ≤ bandCap (J p e)*n) :
    16*(q p k)^p.h*(k:ℝ)^2 ≤ bandPrice p e * bandPower p n := by
  have hi : (k:ℝ) ≤ carrierCap p e * n := by unfold carrierCap; exact_mod_cast hk
  have hm := pow_le_pow_left₀ (Nat.cast_nonneg k) hi 2
  rw [mul_pow] at hm
  have hn : (1:ℝ) ≤ n := Nat.one_le_cast.mpr h.finite
  have hq : q p k ≤ (1+carrierCap p e^2)*(n:ℝ)^2 := by
    rw [q,μ_pi p h.width]
    nlinarith only [hm,hn]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (q_pos _ _).le hq (show 0 ≤ p.h by linarith [h.box.hh]))
      (by norm_num : (0:ℝ) ≤ 16)) hm (sq_nonneg _) (by positivity)) ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),bandPrice,bandPower,
    Real.rpow_add h.nn,Real.rpow_two,Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two]
  exact le_of_eq (by ring)

theorem allowance (v : X) : 0 ≤ toneAllowance p n e a v :=
  div_nonneg (mul_nonneg (mul_nonneg (bandPrice_nn _ _) (bandPower_nn _ _)) (norm_nonneg _))
    h.positive.le

theorem tone_size (i : Fin (J p e+1)) (m : Fin (J p e)) (v : X) :
    ‖tone p e a v (carrier n i m) m.val‖ ≤ Real.sqrt (toneAllowance p n e a v) := by
  have hs := h.box.tone_bound h.width h.positive (h.base i m m.isLt)
    (h.time (site _ _)) v
  apply Real.le_sqrt_of_sq_le
  exact hs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.price_bound (carrier_limit h.above _ _)) (norm_nonneg _)) h.positive.le)

end BandReady

end FoldManifolds

