module
public import Solution.PacketBand.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The nonlinear return has arbitrary moderate relative accuracy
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

def returnPrice (p : Data) (e : ℝ) := 28+56*weakPrice p e

namespace Moderate

theorem rpow_ge_one (h : Moderate p α) (h₀ : ∀ e, 1 ≤ α e) (r : ℝ) :
    Moderate p (fun e => (α e)^r) := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  apply Subexp.mono (h.pow m)
  exact Eventually.of_forall fun e => by
    rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h₀ e)) _),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (h₀ e) hm.le

theorem carrier (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) : Moderate p (carrierCap p) := by
  have hi := threshold hB hπ
  exact ((((hi.plus (const hB 1) hB).mul hi).mul (const hB 4)).plus (const hB 1) hB).by_eq
    (fun e => by simp [carrierCap,bandCap])

theorem pulse (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) : Moderate p (pulsePrice p) := by
  have hf := threshold hB hπ
  have hc := (carrier hB hπ).pow 2
  have hr := ((const hB 1).plus hc hB).rpow_ge_one
    (fun e => le_add_of_nonneg_right (sq_nonneg _)) p.h
  exact (((hf.plus (const hB 1) hB).mul hf).pow 2).mul (((const hB 16).mul hr).mul hc)

theorem weak_price (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) : Moderate p (weakPrice p) :=
  ((const hB _).mul (pulse hB hπ)).mul (reciprocal hB)

theorem return_price (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) : Moderate p (returnPrice p) :=
  (const hB 28).plus ((const hB 56).mul (weak_price hB hπ)) hB

end Moderate

def pulseError (p : Data) (e a : ℝ) := fluxLoss p e a * returnPrice p e

theorem Moderate.pulse_error {M : ℝ} (g : ForceJets p m K V C M)
    (h : Moderate p α) (hB : 1 ≤ p.B) (hπ : p.L = Real.pi)
    (hb : b ∈ Ioc 0 (Real.exp (-1))) (hA : 0 < A) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), pulseError p e (drive p b e) * α e ≤ A := by
  simpa only [pulseError,mul_assoc] using
    ((Moderate.return_price hB hπ).mul h).flux g hB hπ hb hA

theorem BandReady.error_nn (h : BandReady p n e a) : 0 ≤ pulseError p e a := by
  have hp := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_two (productScale_nonneg p)) (mul_nonneg zero_le_two h.box.wpos.le))
      (pulsePrice_nn p e)) (inv_nonneg.mpr h.box.he.1.le)
  exact mul_nonneg h.box.loss_nn (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hp))

end FoldManifolds

