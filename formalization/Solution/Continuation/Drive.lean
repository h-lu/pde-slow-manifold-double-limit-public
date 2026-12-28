module
public import Solution.Continuation.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Off-band estimates for the resolvent and its differentiated equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

/-- An exact mixed response after subtraction of the diagonal in the exceptional row. -/
structure BandDrive (p : Data) (e : ℝ) (j : ℕ) (L R D τ x M N : ℝ)
    (F X₀ : Path) (af as₀ : ℝ → ℝ) : Prop where
  time : τ ∈ stepInterval p e
  cont : Continuous F
  response : X₀ = mixedInverse p e τ j x F
  nonneg : 0 ≤ M
  slow_nn : 0 ≤ N
  initial : |x| + N ≤ D^2*M
  total : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ D^12*(‖X₀ t‖+M)
  fast_cost : Area (past p e) (last p e) (D^12*(rowDecay p j*M)) af
  slow_cost : Area (past p e) (last p e) (N + D^12*(rowDecay p j*M)) as₀
  fast : ∀ k, CloseFast p e j k → ∃ a,
    RowFactor (past p e) (last p e) (fastGap p e j k) (D^6) a ∧
    ∀ t ∈ stepInterval p e, |(F t).fst k - a t * (X₀ t).fst k| ≤
      L*(‖selectRows (farFast p e j) (X₀ t).fst‖ + ‖selectRows (farSlow j) (X₀ t).snd‖) +
      R*rowDecay p j*‖selectedSlow j (X₀ t)‖ + af t
  slow : ∀ t ∈ stepInterval p e, |(F t).snd j| ≤ e*L*‖X₀ t‖ + as₀ t

namespace BandDrive

variable (h : BandDrive p e j L R D τ x M N F X₀ af as₀)
  (g : BandGate p e j L R H D) (hA : 0 ≤ A)
  (hx : ∀ t ∈ stepInterval p e, ‖X₀ t‖ ≤ A)
include h g hA hx

omit g hA hx in
theorem continuous : Continuous X₀ := by
  rw [h.response]; exact linearMixed_continuous _ _ _ _ _ _ _ h.cont

omit g hx in
theorem spread_nn : 0 ≤ rowDecay p j*(A+M) :=
  mul_nonneg (by unfold rowDecay; positivity) (add_nonneg hA h.nonneg)

omit g h hx in
theorem spread_le : rowDecay p j*M ≤ rowDecay p j*(A+M) :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by unfold rowDecay; positivity)

theorem packets (ht : t ∈ stepInterval p e) :
    Packet p e (μ p) j (D^14*(A+M)) (selectRows (farFast p e j) (X₀ t).fst) ∧
    Packet p e (slowRate p e) j (D^14*(A+M)) (selectRows (farSlow j) (X₀ t).snd) := by
  have hm := h.nonneg
  have hD := g.pos
  have hb (r) (hr : r ∈ stepInterval p e) : ‖F r‖ ≤ D^12*(A+M) :=
    (h.total r hr).trans (mul_le_mul_of_nonneg_left (by linarith [hx r hr]) (by positivity))
  have hp := mixedInverse_packets g.length g.ep g.row ht h.cont hb τ x
  have hc : 2*(D^12*(A+M))*(μ p 1*e/4)⁻¹ ≤ D^14*(A+M) := by
    refine (mul_le_mul_of_nonneg_left g.inv (by positivity : 0 ≤ 2*(D^12*(A+M)))).trans ?_
    exact (show 2*(D^12*(A+M))*D = 2*(D^13*(A+M)) by ring).le.trans
      (g.pow_budget (by norm_num) (add_nonneg hA hm) 13)
  rw [h.response]
  exact ⟨hp.1.mono g.ep.le hc,hp.2.mono g.ep.le hc⟩

theorem far (ht : t ∈ stepInterval p e) :
    ‖selectRows (farFast p e j) (X₀ t).fst‖ ≤ D^14*(rowDecay p j*(A+M)) ∧
    ‖selectRows (farSlow j) (X₀ t).snd‖ ≤ D^14*(rowDecay p j*(A+M)) := by
  have hp := h.packets g hA hx ht
  have hc : D^14*(A+M)/j ≤ D^14*(rowDecay p j*(A+M)) := by
    have hD := g.pos
    rw [div_eq_mul_inv,mul_assoc,mul_comm (A+M)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right (inv_le_rowDecay _ g.row)
      (add_nonneg hA h.nonneg)
  exact ⟨hp.1.norm.trans hc,hp.2.norm.trans hc⟩

end BandDrive

end FoldManifolds

