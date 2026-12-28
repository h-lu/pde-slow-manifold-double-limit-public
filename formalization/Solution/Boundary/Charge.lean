module
public import Solution.Boundary.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform and time-integrated estimates for the boundary correction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}

def edgeFeedback (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (x u : D) (j : ℕ) : Path :=
  fun t => obs p i (rhsJac p n e t (readPrefix p n e f (j+1) x t) (0,jetEdge p n e f x u j t))

def edgeEnvelope (p : Data) (e : ℝ) (j : ℕ) (N P : ℝ) (t : ℝ) :=
  4*N^8*(rowDecay p j*P) + 2*N^3*P*pulse (bandWidth p e j) (last p e) t

theorem rowDecay_le_one (hh : 1/2 < p.h) (hj : 0 < j) : rowDecay p j ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj)
    (neg_nonpos.mpr (le_min (by linarith) zero_le_one))

theorem square_inv_row (p : Data) (hj : 0 < j) : ((j:ℝ)⁻¹)^2 ≤ rowDecay p j := by
  have hh : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [sq]
  exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hh)).trans
    (inv_le_rowDecay p hj)

namespace ColumnGate
variable (g : ColumnGate p l b C M e j H N)
include g

theorem envelope_total (hp : 0 ≤ P₀) (t : ℝ) : edgeEnvelope p e j N P₀ t ≤ N^10*P₀ := by
  have hn := g.pos
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp (rowDecay_le_one g.order g.row))
    (by positivity : 0 ≤ 4*N^8)
  have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ 2*N^3*P₀) (pulse_le g.gap.le (last p e) t)
  have h₃ := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ N by linarith [g.large])
    (by positivity : 0 ≤ N^8*P₀)
  unfold edgeEnvelope
  linarith only [h₁,h₂,h₃,g.pow hp (by decide : 3 ≤ 8),g.pow hp (by decide : 9 ≤ 10)]

theorem envelope_area (hp : 0 ≤ P₀) :
    Area (past p e) (last p e) (N^10*(rowDecay p j*P₀)) (edgeEnvelope p e j N P₀) := by
  have hn := g.pos
  have hr := rowDecay_pos p g.row
  have hu : 0 ≤ 4*N^8*(rowDecay p j*P₀) := by positivity
  have hh := (g.pulse (last p e)).mul (by positivity : 0 ≤ 2*N^3*P₀)
  refine ((Area.constant hu _ _).add hh g.span).mono ?_
  have h₁ := mul_le_mul_of_nonneg_right g.span_le hu
  have h₂ := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ N by linarith [g.large])
    (by positivity : 0 ≤ N^9*(rowDecay p j*P₀))
  unfold timeSpan at h₁
  linarith only [h₁,h₂,g.pow (mul_nonneg hr.le hp) (by decide : 4 ≤ 9)]

theorem edge_charge (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hx : x ∈ wideSet p e) (hi : i ∈ Icc (-p.h) p.h)
    (hy : TiltBounds p e x.fst j H N d (readStep n f j x))
    (hu : |u.fst| ≤ P₀) (hv : pastCost p l b C e x.fst*|u.fst| ≤ P₀) :
    Charge p e j (N^10*P₀) (N^10*(rowDecay p j*P₀+0)) (N^10*(rowDecay p j*P₀+0))
      (edgeFeedback p n e i f x u j) := by
  have hn := g.pos
  have hr := rowDecay_pos p g.row
  have hd := hy.size.1
  have hp := (abs_nonneg _).trans hu
  have hw : d*|u.fst| ≤ P₀ := (mul_le_of_le_one_left (abs_nonneg _) hy.size.2).trans hu
  have hh (t) (ht : t ∈ stepInterval p e) :
      ‖edgeFeedback p n e i f x u j t‖ ≤ edgeEnvelope p e j N P₀ t := by
    have hs := (h.step_feedback he g.parameter.2 g.row ht hi n
      (readPrefix p n e f (j+1) x t) (jetEdge p n e f x u j t)).1
    refine hs.trans ((mul_le_mul g.lip_le ((norm_obs_le _ hi.2 _).trans
      (jetEdge_bound g h.toCutDomain he hx u hy t)) (norm_nonneg _) hn.le).trans ?_)
    have h₁ := mul_le_mul (square_inv_row p g.row) hv
      (mul_nonneg (pastCost_nonneg h.toCutDomain he.1 hx.1.1) (abs_nonneg _)) hr.le
    have h₂ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ N^7*rowDecay p j)
    have ht' := pulse_pos (bandWidth p e j) (last p e) t
    have h₃ := mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ pulse (bandWidth p e j) (last p e) t*N^2)
    have h₄ : ((j:ℝ)⁻¹)^2*(pastCost p l b C e x.fst*|u.fst|) ≤ N^7*(rowDecay p j*P₀) :=
      h₁.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ g.one))
    unfold edgeEnvelope
    linarith only [mul_le_mul_of_nonneg_left h₂ hn.le,
      mul_le_mul_of_nonneg_left h₃ hn.le,mul_le_mul_of_nonneg_left h₄ hn.le]
  rw [add_zero]
  exact Charge.of_norm (g.envelope_area hp) (fun t ht => (hh _ ht).trans (g.envelope_total hp t)) hh

end ColumnGate

end FoldManifolds

