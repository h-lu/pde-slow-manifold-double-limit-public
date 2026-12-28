module
public import Solution.PacketBand.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform times and the high-frequency spectral gap of the packet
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

def packetRate (e : ℝ) (n : ℕ) := e*(n:ℝ)^2/2
variable {A₀ A₁ : Fin (J p e+1)} {B₀ B₁ : Fin (J p e)} {F₀ : Fin (J p e+1) → ℝ}

namespace BandReady
variable (h : BandReady p n e a)
include h

theorem above : J p e ≤ n := by linarith [h.rank]
theorem finite : 0 < n := (J_pos p e).trans_le h.above
theorem nn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.finite
theorem rate : 0 < packetRate e n := half_pos (mul_pos h.box.he.1 (sq_pos_of_pos h.nn))

theorem span : 1/packetRate e n ≤ stepLength p e := by
  rw [div_le_iff₀ h.rate,stepLength]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show last p e ≤ last p e - past p e by linarith [(past_bounds p h.box.hh e).2]) h.rate.le)
  unfold packetRate
  linarith only [h.horizon]

omit h in
theorem site (i : Fin (J p e+1)) (m : Fin (J p e)) : n ≤ carrier n i m :=
  le_trans (by omega : n ≤ 4*n) (carrier_start _ _ _)

theorem base (i : Fin (J p e+1)) (m : Fin (J p e)) (hj : j < J p e) :
    j < carrier n i m := (hj.trans_le h.above).trans_le (site _ _)

theorem time (hk : n ≤ k) : 1 ≤ e*(k:ℝ)^2*last p e :=
  (show (1:ℝ) ≤ 2 by norm_num).trans (h.horizon.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.nn.le (Nat.cast_le.mpr hk) _) h.box.he.1.le)
      h.box.last_nn))

theorem gap (hk : n ≤ k) : packetRate e n ≤ slowRate p e k + -(e*M p e) := by
  have hm : (2:ℝ)*(J p e:ℝ) ≤ n := by exact_mod_cast h.rank
  have hj : (1:ℝ) ≤ J p e := Nat.one_le_cast.mpr (J_pos p e)
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*(J p e:ℝ) by positivity) hm 2
  have h₂ := pow_le_pow_left₀ h.nn.le (Nat.cast_le.mpr hk) 2
  rw [slowRate,packetRate,M_pi h.width,μ_pi _ h.width,mul_div_assoc,
    ← sub_eq_add_neg,← mul_sub]
  exact mul_le_mul_of_nonneg_left (by nlinarith) h.box.he.1.le

end BandReady

end FoldManifolds
