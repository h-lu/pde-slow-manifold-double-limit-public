module
public import Solution.Frequency.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformity under the allowed changes of observation time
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

namespace TurnSample
variable (g : TurnSample p l b C M N D₀ H L B e σ j U η ε τ u)
include g

theorem close_rate (ht : |t-u| ≤ U^8*turnSize p e τ u j) :
    |e*μ p j*(t-u)| ≤ 1 := by
  have hu := g.budget.pos
  have hm := (mul_le_of_le_one_left (μ_nonneg p j) g.rate.2).trans g.freq
  rw [abs_mul,abs_of_nonneg (mul_nonneg g.rate.1.le (μ_nonneg _ _))]
  refine (mul_le_mul hm ht (abs_nonneg _) hu.le).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact (g.input (by decide)).le.trans g.unit_room

theorem close_time (ht : |t-u| ≤ U^8*turnSize p e τ u j) :
    |t-u| ≤ spacing j*layerTime p e j := by
  have hu := g.budget.pos
  have hd := turnSize_pos p e τ u j
  have hm : fastRate p e j ≤ U := by
    unfold fastRate
    linarith only [g.freq,mul_le_of_le_one_left (μ_nonneg p j) g.rate.2,hu]
  rw [spacing,layerTime,← mul_inv,← one_div,le_div_iff₀
    (mul_pos (Nat.cast_pos.mpr g.self.second) g.pos)]
  refine (mul_le_mul ht (mul_le_mul g.rank hm g.pos.le hu.le) (mul_nonneg (Nat.cast_nonneg _) g.pos.le)
    (by positivity)).trans ?_
  rw [mul_right_comm _ (turnSize p e τ u j),← sq,← pow_add]
  exact (g.input (by decide)).le.trans g.unit_room

theorem observe (ht : |t-u| ≤ U^8*turnSize p e τ u j) (hT : u+ε ≤ T) :
    Observation p e τ u T (turnSize p e τ u j) η j t := by
  have hh := g.close_rate ht
  have hx := g.close_time ht
  have hj : spacing j < 1 := inv_lt_one_of_one_lt₀ (by linarith [g.elapsed.rank])
  have h₀ : τ < t := by
    have hs := mul_lt_of_lt_one_left g.layer hj
    linarith only [hx,hs,g.long,neg_le_abs (t-u)]
  have h₁ : t < T := by linarith only [hT,(abs_le.mp ht).2,g.input (by decide : 8 ≤ 32)]
  exact ⟨⟨h₀,h₁⟩,hx,by rw [g.small]; exact g.elapsed.hidden hh,
    by rw [g.small]; exact g.elapsed.high hh⟩

theorem visible (ht : |t-u| ≤ U^8*turnSize p e τ u j) :
    turnSize p e τ u j ≤ η*attenuation e (μ p (j-1)) (t-τ) := by
  rw [g.small]
  exact g.elapsed.visible g.rate.1 (g.close_rate ht)

theorem small_label (hr : ε ≤ 2*p.r) : turnSize p e τ u j < 2*p.r :=
  g.amplitude.trans_lt (g.short.trans_le hr)

theorem seed_room (hd : ε ≤ p.d) : (rootLip p+1)*turnSize p e τ u j ≤ p.d :=
  (mul_le_mul_of_nonneg_right g.budget.initial (turnSize_pos _ _ _ _ _).le).trans
    (g.short_input.le.trans hd)

theorem full_room (hs : ∀ t ∈ Icc τ T, |A t|+ε ≤ p.d) (t : ℝ) (ht : t ∈ Icc τ T) :
    |A t|+freeCost p l b C e*turnSize p e τ u j < p.d :=
  (add_lt_add_right ((mul_le_mul_of_nonneg_right g.budget.free
    (turnSize_pos _ _ _ _ _).le).trans_lt g.short_input) _).trans_le (hs t ht)

end TurnSample

end FoldManifolds
