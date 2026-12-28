module
public import Solution.Assembly.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combining the shifted forcing and extra boundary or truncation errors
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

def columnCost (D : ℝ) := (D^12)^32

def columnUniform (p : Data) (l : ℕ) (b C M H : ℝ) :=
  2*H*(1+slowCharge p l b C M H)

structure ColumnGate (p : Data) (l : ℕ) (b C M e : ℝ) (j : ℕ) (H D : ℝ) : Prop extends
    ShiftGate p l b C M e j H D where
  tiny : (D^12)^16 * rowDecay p j ≤ 1

namespace ColumnGate
variable (g : ColumnGate p l b C M e j H D)
include g

theorem pow {u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (hm : m ≤ n) : D^m*u ≤ D^n*u :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.one hm) hu

theorem uniform_nn (h : ForceJets p l K b C M) : 0 ≤ columnUniform p l b C M H := by
  have := g.slow_nn h
  have := zero_le_one.trans g.H_one
  unfold columnUniform; positivity

theorem big : D ≤ D^12 := by
  simpa only [pow_one] using pow_le_pow_right₀ g.one (by decide : 1 ≤ 12)

theorem response :
    ResponseGate p e j (forceLip p l b C) (remoteBase p l b C e) H (D^12) := by
  have hd := g.big
  exact ⟨⟨g.order,g.length,g.parameter,g.row,g.entry,g.lip,g.remote,g.large.trans hd,
    g.lip_le.trans hd,g.remote_le.trans hd,g.uniform.trans hd,g.inv.trans hd,g.fast.trans hd,
    g.slow,(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (g.one.trans hd) (by decide : 5 ≤ 16))
      (rowDecay_pos _ g.row).le).trans g.tiny⟩,
    g.span_le.trans hd,g.tiny⟩

theorem allowance {X₀ : Path} {u z : ℝ} {W : Path}
    (h : ForceJets p l K b C M) (hτ : τ ∈ stepInterval p e)
    (hy : TiltBounds p e τ j H D d Y) (hs : ShiftLoad p l b C M e τ j Y P F)
    (hc : Continuous G) (hx : EqOn X₀ (mixedInverse p e τ j u G) (stepInterval p e))
    (hz : z ∈ Icc 0 P) (hu : |u| ≤ P) (ha : |u| ≤ a)
    (hw : Charge p e j (D^10*P) (D^10*(rowDecay p j*P+z)) (D^10*(rowDecay p j*P+z)) W)
    (hv : ∀ t ∈ stepInterval p e, StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (X₀ t) (G t - (F+W) t)) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (columnCost D) (columnUniform p l b C M H) P a d z (X₀ t) := by
  have hD := g.pos
  have hp := hz.1.trans hz.2
  have hn := g.slow_nn h
  have hb := rowDecay_pos p g.row
  have hz' := hz.1
  have hd := hy.size.1
  have hs' := hs.charge h g.toShiftGate hy hp
  have hg := hs'.add hw g.span
  have hi : |u| + slowCharge p l b C M H*d*P ≤ D^12*P := by
    have h₁ := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hn hy.size.2).trans g.slow_le) hp
    have h₂ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
      (mul_nonneg hD.le hp)
    linarith only [hu,h₁,h₂,le_mul_of_one_le_left hp g.one,g.pow hp (by decide : 2 ≤ 12)]
  have add_bound {r : ℝ} (hr : 0 ≤ r) : D^10*r+D^10*r ≤ D^12*r := by
    have h₁ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by linarith [g.large])
      (by positivity : 0 ≤ D^10*r)
    linarith only [h₁,g.pow hr (by decide : 11 ≤ 12)]
  have h₁ := add_bound (by positivity : 0 ≤ rowDecay p j*P+z)
  have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := rowDecay p j*P) hz')
    (show 0 ≤ D^10 by positivity)
  have h₃ := g.pow (mul_nonneg hb.le hp) (by decide : 3 ≤ 10)
  obtain ⟨af,as₀,hdv⟩ := hg.drive g.response hτ hc rfl hz.1 hz.2
    (by positivity) hi (by linarith only [g.pow hp (by decide : 3 ≤ 10),add_bound hp])
    (by linarith only [h₁,h₂]) (by linarith only [h₁,h₂,h₃])
    (fun r hr => by rw [← hx hr]; exact hv r hr)
  rw [hx ht]
  exact hdv.column g.response ha hd hn ht

end ColumnGate

end FoldManifolds
