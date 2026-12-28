module
public import Solution.Lower.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbation of the two columns under the inverse label map
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}


namespace TurnSample
variable (g : TurnSample p l b C M N D₀ H L B e σ j U η ε (past p e) u)
include g

theorem adjusted_small (ha : a = turnSize p e (past p e) u j) :
    (4/3*U+1)*a ≤ η := by
  subst a
  refine le_trans ?_ (g.minuscule (by decide : 2 ≤ 32))
  exact mul_le_mul_of_nonneg_right (by nlinarith [g.budget.large]) (turnSize_pos _ _ _ _ _).le

theorem adjusted_change (q : WaveLaunch p pde l K b C M e (past p e) T δ A k)
    (hd : RootStability p δ N) (ht : t ∈ Ioo (past p e) T)
    (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r)
    (ha : a = turnSize p e (past p e) u j) (hh : ‖w-v‖ ≤ 4/3*(U*a^2)) (m : ℕ) :
    ‖freeColumn p pde e (past p e) (A (past p e)) k w (modeLabel m) t -
      freeColumn p pde e (past p e) (A (past p e)) k v (modeLabel m) t‖ ≤ U*η*a := by
  have hi := hd.free_change q.toForceJets q.toLaunchTime q.data (A (past p e)) hw hv (modeLabel m)
    (q.span (Ioo_subset_Icc_self ht))
  have hap : 0 < a := ha.symm ▸ turnSize_pos _ _ _ _ _
  rw [modeLabel_norm,mul_one] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_right g.budget.change (norm_nonneg _)).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ g.budget.pos.le
  linarith only [hh,mul_le_mul_of_nonneg_right (g.adjusted_small ha) hap.le,sq_nonneg a]

theorem adjusted_time (q : WaveLaunch p pde l K b C M e (past p e) T δ A k)
    (hd : RootStability p δ N) (ht : t ∈ Ioo (past p e) T)
    (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r)
    (ha : a = turnSize p e (past p e) u j) (hh : ‖w‖ ≤ 4/3*(U*a)) (h₁ : ‖v‖ = a)
    (hw' : clip (j+1) w = w) (hv' : clip (j+1) v = v) :
    ‖freeVelocity p pde e (past p e) (A (past p e)) k w t -
      freeVelocity p pde e (past p e) (A (past p e)) k v t‖ ≤ U*η := by
  have hm (z : W) (hz : ‖z‖ < 2*p.r) (hc : clip (j+1) z = z) :=
    (q.time_shift hd hz (Nat.succ_pos _) hc ht).trans
      (mul_le_mul_of_nonneg_right g.budget.time (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (homVelocity p e A t) _).trans ?_
  rw [norm_sub_rev (homVelocity _ _ _ _)]
  refine (add_le_add (hm w hw hw') (hm v hv hv')).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh,h₁,g.adjusted_small ha]) g.budget.pos.le

theorem finite_small (hv : ‖v‖ ≤ 4/3*‖w‖) (hw : ‖w‖ ≤ U*turnSize p e (past p e) u j) :
    ‖v‖ ≤ U^4*turnSize p e (past p e) u j := by
  have hh : 4/3*U ≤ U^4 := (le_trans (by nlinarith [g.budget.large] : 4/3*U ≤ U^2)
    (pow_le_pow_right₀ g.cap (by decide)))
  linarith only [hv,hw,mul_le_mul_of_nonneg_right hh (turnSize_pos p e (past p e) u j).le]

end TurnSample

end FoldManifolds

