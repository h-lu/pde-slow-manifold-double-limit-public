module
public import Solution.Rows.Packets
public import Solution.Mixed.LinearBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection bounds for off-resonance parts of the mixed integral
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e M L D : ℝ} {m j k n : ℕ}

variable {a : ℕ → ℝ} {v : X} {l u t τ B x c : ℝ} {F : Path}

theorem selectRows_inter (S R : ℕ → Prop) (v : X) :
    selectRows S (selectRows R v) = selectRows (fun i => S i ∧ R i) v := by
  apply eq_of_coords
  intro i
  by_cases h : S i <;> simp [selectRows_apply,h]

theorem Packet.zero (he : 0 ≤ e) (hD : 0 ≤ D) :
    Packet p e a j D 0 := by
  have := μ_nonneg p 1
  exact ⟨by rw [norm_zero]; positivity,fun _ _ ha _ => by rw [map_zero,norm_zero]; positivity⟩

theorem Packet.scale (h : Packet p e a j D v) (he : 0 ≤ e) (hc : |c| *D ≤ M) :
    Packet p e a j M (c • v) := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h.norm (abs_nonneg c)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (by positivity)
  intro S A hA hi
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.away S A hA hi) (abs_nonneg c)).trans ?_
  have := μ_nonneg p 1
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hA.le

theorem green_packet {g : ℝ → X} {S : ℕ → Prop}
    (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j)
    (ht : t ∈ Icc l u) (hc : Continuous g)
    (hb : ∀ r ∈ Icc l u, ‖g r‖ ≤ B)
    (hn : ∀ i, S i → bandWidth p e j ≤ |a i-slowRate p e j|) :
    Packet p e a j (2*B*(μ p 1*e/4)⁻¹)
      (selectRows S (green (fun i => a i-slowRate p e j) l u g t)) := by
  have h₀ := μ_pos p hL one_pos
  have hB := (norm_nonneg _).trans (hb _ ht)
  constructor
  · refine (green_gap (bandWidth_pos hL he hj) hn ht hc hb).trans_eq ?_
    rw [bandWidth,div_eq_mul_inv B,mul_inv]; ring
  intro R A hA hR
  rw [selectRows_inter]
  refine (green_gap hA (d := fun i => a i-slowRate p e j)
    (R := fun i => R i ∧ S i) (fun _ hi => hR _ hi.1) ht hc hb).trans ?_
  field_simp
  linarith

theorem mixedInverse_packets (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j)
    (ht : t ∈ stepInterval p e) (hc : Continuous F) (hb : ∀ r ∈ stepInterval p e, ‖F r‖ ≤ B)
    (τ x : ℝ) :
    let v := mixedInverse p e τ j x F t
    let D := 2*B*(μ p 1*e/4)⁻¹
    Packet p e (μ p) j D (selectRows (farFast p e j) v.fst) ∧
      Packet p e (slowRate p e) j D (selectRows (farSlow j) v.snd) := by
  dsimp only [mixedInverse]
  rw [linearMixed_far_slow]
  exact ⟨green_packet hL he hj ht (fastCL.continuous.comp hc)
      (fun r hr => (WithLp.norm_fst_le _ _).trans (hb _ hr)) (fun _ hi => le_of_not_gt hi),
    green_packet hL he hj ht (slowCL.continuous.comp hc)
      (fun r hr => (WithLp.norm_snd_le _ _).trans (hb _ hr))
      (fun _ hi => slowGap_separated hL he hi)⟩


end FoldManifolds
