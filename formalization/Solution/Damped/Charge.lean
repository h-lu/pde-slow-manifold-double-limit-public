module
public import Solution.Damped.Future
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charges for the distinguished row and the exceptional fast row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t i K b C M H D A B U V a : ℝ} {n l j k : ℕ}
  {x y w : E} {z : ℝ × E}
variable {d P : ℝ} {Y Z F G : Path} {v : ℝ → ℝ}

variable {R : ℝ}

namespace BandColumn
variable (h : ForceJets p l K b C M) (g : BandColumn p l b C M e j H D)
  (hy : TiltBounds p e τ j H D d Y)
  (hp : 0 ≤ P) (hs : DampedLoad p l b C M e τ j Y P R F)
include h g hy hp hs

variable (hd' : bandFactor p e R*d ≤ 1)
include hd'

theorem damped_total (ht : t ∈ stepInterval p e) : ‖F t‖ ≤ D^3*P := by
  have hD := g.pos
  have hu := scaled hy (bandFactor_pos p e R).le hd'
  have h₁ : D*P ≤ D^2*P :=
    mul_le_mul_of_nonneg_right (by nlinarith [g.one]) hp
  have h₂ : 2*(D^2*P) ≤ D^3*P := by
    linarith only [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
      (by positivity : 0 ≤ D^2*P)]
  rcases le_total t τ with h₀|h₀
  · linarith only [(pastDamped g hs ht h₀).total,(pulse_bound (τ := τ) g hp t).2,h₁,h₂]
  · exact (futureDamped h g hy hp hs hd' ht h₀).total.trans ((mul_le_mul_of_nonneg_left
      (steady h g hu hp).2 (by norm_num)).trans h₂)

theorem damped_charge : Charge p e j (D^3*P) (D^10*(rowDecay p j*P))
    (slowCharge p l b C M H*(bandFactor p e R*d)*P+D^3*(rowDecay p j*P)) F := by
  have hD := g.pos
  have hu := scaled hy (bandFactor_pos p e R).le hd'
  have hδ := rowDecay_pos p g.row
  have hB : 0 ≤ D^8*rowDecay p j*P := by positivity
  have hc := (Area.constant hB _ _).add (pulse_integral g hp τ) g.span
  have hv := (slow_integral h g hu hp).add (pulse_integral g hp τ) g.span
  have hL : timeSpan p e*(D^8*rowDecay p j*P)+D^3*(rowDecay p j*P) ≤ D^10*(rowDecay p j*P) := by
    have h₁ := mul_le_mul_of_nonneg_right g.span_le hB
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.one (by decide : 3 ≤ 9))
      (mul_nonneg hδ.le hp)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
      (by positivity : 0 ≤ D^9*rowDecay p j*P)]
  refine ⟨fun _ ht => damped_total h g hy hp hs hd' ht,⟨_,hc.mono hL,?_⟩,⟨_,hv,?_⟩⟩
  · intro t ht k hk
    rcases le_total t τ with ha|ha
    · exact ((pastDamped g hs ht ha).fast k hk).trans (le_add_of_nonneg_left hB)
    · exact ((futureDamped h g hy hp hs hd' ht ha).fast k hk).trans
        (le_add_of_nonneg_right (pulse_bound g hp _).1)
  · intro t ht
    have h₁ := (pulse_bound (τ := τ) g hp t).1
    refine (coord_le _ _).trans ?_
    rcases le_total t τ with ha|ha
    · exact (pastDamped g hs ht ha).slow.trans ((mul_le_of_le_one_left h₁
        (show e ≤ 1 by linarith [g.parameter.2])).trans
          (le_add_of_nonneg_left (mul_nonneg g.ep.le (steady h g hu hp).1)))
    · exact (futureDamped h g hy hp hs hd' ht ha).slow.trans (le_add_of_nonneg_right h₁)

end BandColumn



end FoldManifolds

