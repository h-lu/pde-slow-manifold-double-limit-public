module
public import Solution.Reentry.Recover
public import Solution.RankMargin.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flatness of the recovery error with every moderate multiplier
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

namespace Moderate

theorem threshold (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) :
    Moderate p (fun e => (J p e:ℝ)) := by
  apply Subexp.mono (weight hB)
  refine Eventually.of_forall fun e => ?_
  rw [Nat.abs_cast,q,μ_pi _ hπ]
  nlinarith [show (1:ℝ) ≤ J p e by exact_mod_cast J_pos p e]

theorem threshold_pow (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) (r : ℝ) :
    Moderate p (fun e => (J p e:ℝ)^r) := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  apply Subexp.mono ((threshold hB hπ).pow m)
  exact Eventually.of_forall fun e => by
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (J_pos p e)) hm.le

theorem weak_gain (hB : 1 ≤ p.B) (hπ : p.L = Real.pi) :
    Moderate p (weakBlockGain p) :=
  (threshold hB hπ).mul ((const hB _).mul (weight_power hB))

theorem flux {M : ℝ} (g : ForceJets p m K V C M)
    (h : Moderate p α) (hB : 1 ≤ p.B) (hπ : p.L = Real.pi)
    (hb : b ∈ Ioc 0 (Real.exp (-1))) (hA : 0 < A) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), fluxLoss p e (drive p b e) * α e ≤ A := by
  have hl : Moderate p (stepLength p) := (entry_frequency hB).length g
  have ht := (((weak_gain hB hπ).mul
    ((const hB (productScale p*(2*slowWidth p))).mul hl)).mul h).drive_small hB hb hA
  filter_upwards [ht,self_mem_nhdsWithin] with e he he'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (le_abs_self _)
    (drive_pos hB hb.1 he').le).trans he)
  unfold fluxLoss feedbackLip
  exact le_of_eq (by ring)

end Moderate

end FoldManifolds

