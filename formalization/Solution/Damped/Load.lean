module
public import Solution.Damped.Starting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Damped variation on the past side of a mixed boundary problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

structure DampedLoad (p : Data) (l : ℕ) (b C M e τ : ℝ) (j : ℕ) (Y : Path) (P R : ℝ)
    (F : Path) : Prop where
  margin : R ∈ Icc 0 (bandWidth p e j)
  time : τ ∈ stepInterval p e
  bound : ∀ t ∈ stepInterval p e, ∃ a ≥ 0, (pulse R τ t * pastWeight p e τ (j-1) t) * a ≤ P ∧
    ShiftRows p e j (tilt p e τ j t * (sourceSize p l b C M (Y t)*a))
      (tilt p e τ j t * (fastSize p l b C M e j (Y t)*a)) (F t)

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}
variable {d P : ℝ} {Y Z F G : Path} {v : ℝ → ℝ}

variable {R : ℝ}

namespace BandColumn
variable (h : ForceJets p l K b C M) (g : BandColumn p l b C M e j H D)
  (hy : TiltBounds p e τ j H D d Y)
  (hp : 0 ≤ P) (hs : DampedLoad p l b C M e τ j Y P R F)
include h g hy hp hs

omit h hy hp in
theorem pastDamped (ht : t ∈ stepInterval p e) (h₀ : t ≤ τ) :
    ShiftRows p e j (pulseLoad p e τ j D P t) (pulseLoad p e τ j D P t) (F t) := by
  obtain ⟨a,ha,hb,hw⟩ := hs.bound t ht
  have hD := g.pos
  have hu : tilt p e τ j t * (D*a) ≤ pulseLoad p e τ j D P t := by
    have h₁ := mul_le_mul_of_nonneg_right (pulse_past g.length g.ep g.row h₀ hs.margin.2)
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

end BandColumn

end FoldManifolds

