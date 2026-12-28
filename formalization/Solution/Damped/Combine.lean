module
public import Solution.Damped.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mixed inverse bound without uniform control on future variations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

variable {n l : ℕ} {K C a d P u i z : ℝ} {Y G W : Path}

theorem BandColumn.damped_allowance
    (g : BandColumn p l b C M e j H D)
    (h : ForceJets p l K b C M) (hτ : τ ∈ stepInterval p e)
    (hy : TiltBounds p e τ j H D d Y) {R : ℝ}
    (hs : DampedLoad p l b C M e τ j Y P R F) (hw' : bandFactor p e R*d ≤ 1)
    (hc : Continuous G) (hx : EqOn X₀ (mixedInverse p e τ j u G) (stepInterval p e))
    (hu : |u| ≤ P) (ha : |u| ≤ a)
    (hw : Charge p e j (D^10*P) (D^10*(rowDecay p j*P+0)) (D^10*(rowDecay p j*P+0)) W)
    (hv : BandFeedback p e j (forceLip p l b C) (remoteBase p l b C e)
      D X₀ (G - (F+W))) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (D^36) (columnUniform p l b C M H) P a (bandFactor p e R*d) 0 (X₀ t) := by
  have hD := g.pos
  have hp := (abs_nonneg _).trans hu
  have hn := g.slow_nn h
  have hb := rowDecay_pos p g.row
  have hd := mul_nonneg (bandFactor_pos p e R).le hy.size.1
  have hs' := g.damped_charge h hy hp hs hw'
  rw [add_zero] at hw
  have hg := hs'.add hw g.span
  have hi : |u| + slowCharge p l b C M H*(bandFactor p e R*d)*P ≤ D^2*P := by
    have h₁ := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hn hw').trans g.slow_le) hp
    have h₂ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
      (mul_nonneg hD.le hp)
    linarith only [hu,h₁,h₂,le_mul_of_one_le_left hp g.one]
  have add_bound {r : ℝ} (hr : 0 ≤ r) : D^10*r+D^10*r ≤ D^12*r := by
    have h₁ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
      (by positivity : 0 ≤ D^10*r)
    linarith only [h₁,g.pow_mono hr (by decide : 11 ≤ 12)]
  have h₁ := add_bound (by positivity : 0 ≤ rowDecay p j*P)
  have h₃ := g.pow_mono (mul_nonneg hb.le hp) (by decide : 3 ≤ 10)
  obtain ⟨af,as₀,hdv⟩ := (hv.replace_path hx).drive g.toBandGate hτ hc rfl hp
    (by positivity) hi (hg.mono (by linarith only [g.pow_mono hp (by decide : 3 ≤ 10),add_bound hp])
      h₁ (by linarith only [h₁,h₃]))
  rw [hx ht]
  exact hdv.column g.toBandGate ha hd hn ht


end FoldManifolds

