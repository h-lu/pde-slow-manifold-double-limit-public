module
public import Solution.Variation.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted forcing before and after the observation time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


structure ShiftLoad (p : Data) (l : ℕ) (b C M e τ : ℝ) (j : ℕ) (Y : Path) (P : ℝ)
    (F : Path) : Prop where
  bound : ∀ t ∈ stepInterval p e, ∃ a ≥ 0, pastWeight p e τ (j-1) t * a ≤ P ∧
    ShiftRows p e j (tilt p e τ j t * (sourceSize p l b C M (Y t)*a))
      (tilt p e τ j t * (fastSize p l b C M e j (Y t)*a)) (F t)

def pulseLoad (p : Data) (e τ : ℝ) (j : ℕ) (D P t : ℝ) :=
  D*P*pulse (bandWidth p e j) τ t

def slowLoad (p : Data) (l : ℕ) (b C M H d P : ℝ) :=
  jacLip p l b C M*(8*H)*d*P

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}
variable {d P : ℝ} {Y Z F G : Path} {v : ℝ → ℝ}

namespace ShiftLoad
variable (h : ForceJets p l K b C M) (g : ShiftGate p l b C M e j H D)
  (hy : TiltBounds p e τ j H D d Y)
  (hp : 0 ≤ P) (hs : ShiftLoad p l b C M e τ j Y P F)
include h g hy hp hs

omit h hy hp in
theorem past (ht : t ∈ stepInterval p e) (h₀ : t ≤ τ) :
    ShiftRows p e j (pulseLoad p e τ j D P t) (pulseLoad p e τ j D P t) (F t) := by
  obtain ⟨a,ha,hb,hw⟩ := hs.bound t ht
  have hD := g.pos
  have hu : tilt p e τ j t * (D*a) ≤ pulseLoad p e τ j D P t := by
    have h₁ := mul_le_mul_of_nonneg_right (pastWeight_step g.length g.ep g.row h₀)
      (mul_nonneg hD.le ha)
    have h₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg hD.le (pulse_pos (bandWidth p e j) τ t).le)
    unfold pulseLoad
    linarith only [h₁,h₂]
  have hl (s : ℝ) : |(1:ℝ)| * (tilt p e τ j t * (min (2*fullLip p l b C) s*a)) ≤
      pulseLoad p e τ j D P t := by
    rw [abs_one,one_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans g.full_le)
      ha) (tilt_pos _ _ _ _ _).le).trans hu
  simpa only [one_smul] using hw.scale g.ep.le (hl _) (hl _)

omit hp hs in
theorem future_fast (ht : t ∈ stepInterval p e) :
    tilt p e τ j t * fastSize p l b C M e j (Y t) ≤ D^8*rowDecay p j := by
  have hD := g.pos
  have hR := h.shiftRemote_nn
  have hF := remoteFactor_nn p g.ep
  have hJ := h.jacLip_nn
  have hδ := rowDecay_pos p g.row
  have h₁ : tilt p e τ j t * ‖Y t‖ ≤ D :=
    (hy.strong t ht).trans ((mul_le_of_le_one_right (by linarith [g.H_one]) hy.size.2).trans g.strong_le)
  have h₂ : tilt p e τ j t * ‖Y t-selectedSlow j (Y t)‖ ≤ D^6*rowDecay p j :=
    (hy.rest t ht).trans (mul_le_of_le_one_right (by positivity) hy.size.2)
  have ht' := tilt_pos p e τ j t
  have ha := mul_le_mul g.jac_le h₂ (by positivity) hD.le
  have hb := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right g.factor_le hδ.le)
    g.shift_le hR (by positivity)) h₁ (by positivity) (by positivity)
  unfold fastSize
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ht'.le).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.one (by decide : 3 ≤ 7)) hδ.le
  have h₄ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
    (by positivity : 0 ≤ D^7*rowDecay p j)
  linarith only [ha,hb,h₃,h₄]

omit hp in
theorem future (ht : t ∈ stepInterval p e) (h₀ : τ ≤ t) :
    ShiftRows p e j (slowLoad p l b C M H d P) (D^8*rowDecay p j*P) (F t) := by
  obtain ⟨a,ha,hb,hw⟩ := hs.bound t ht
  rw [pastWeight_future p g.ep.le _ h₀,one_mul] at hb
  have hJ := h.jacLip_nn
  have hD := g.pos
  have hδ := rowDecay_pos p g.row
  have hH := zero_le_one.trans g.H_one
  have hd := hy.size.1
  have h₁ : tilt p e τ j t * sourceSize p l b C M (Y t) ≤ jacLip p l b C M * (8*H) * d := by
    rw [sourceSize]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (tilt_pos _ _ _ _ _).le).trans
      (by linarith only [mul_le_mul_of_nonneg_left (hy.strong _ ht) hJ])
  rw [← one_smul ℝ (F t)]
  apply hw.scale g.ep.le
  · rw [abs_one,one_mul,← mul_assoc]
    exact mul_le_mul h₁ hb ha (by positivity)
  · rw [abs_one,one_mul,← mul_assoc]
    exact mul_le_mul (future_fast h g hy ht) hb ha (by positivity)

end ShiftLoad

end FoldManifolds

