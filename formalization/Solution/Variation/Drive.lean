module
public import Solution.Variation.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data and off-resonance estimates for a forced mixed response
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

structure ResponseGate (p : Data) (e : ℝ) (j : ℕ) (L R H D : ℝ) : Prop extends
    StepGate p e j L R H D where
  span_le : timeSpan p e ≤ D
  tiny : D^16 * rowDecay p j ≤ 1

/-- The two integral allowances have different costs. Only the slow row
can carry the unsuppressed term N, with a bounded slow-time multiplier. -/
structure Drive (p : Data) (e : ℝ) (j : ℕ) (L R D τ x M N b : ℝ)
    (F X₀ : Path) (af as₀ : ℝ → ℝ) : Prop where
  time : τ ∈ stepInterval p e
  cont : Continuous F
  response : X₀ = mixedInverse p e τ j x F
  external : 0 ≤ b
  max : b ≤ M
  slow_nn : 0 ≤ N
  initial : |x| + N ≤ D*M
  total : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ D*(‖X₀ t‖+M)
  fast_cost : Area (past p e) (last p e) (D*(rowDecay p j*M + b)) af
  slow_cost : Area (past p e) (last p e) (N + D*(rowDecay p j*M + b)) as₀
  fast : ∀ t ∈ stepInterval p e, ∀ k, CloseFast p e j k →
    |(F t).fst k| ≤ L*‖X₀ t - selectedSlow j (X₀ t)‖ +
      R*rowDecay p j*‖selectedSlow j (X₀ t)‖ + af t
  slow : ∀ t ∈ stepInterval p e, |(F t).snd j| ≤ e*L*‖X₀ t‖ + as₀ t

theorem ResponseGate.pow_budget (g : ResponseGate p e j L R H D) {c u : ℝ} (hc : c ≤ 16)
    (hu : 0 ≤ u) (n : ℕ) : c * (D^n*u) ≤ D^(n+1)*u := by
  have := g.pos
  exact (mul_le_mul_of_nonneg_right (hc.trans g.large) (by positivity : 0 ≤ D^n*u)).trans_eq
    (by rw [pow_succ]; ring)

theorem Packet.mono {a : ℕ → ℝ} {u : X} (h : Packet p e a j D u) (he : 0 ≤ e)
    (hc : D ≤ M) : Packet p e a j M u := by
  simpa only [one_smul] using h.scale (c := 1) he (by simpa using hc : |(1:ℝ)| * D ≤ M)

namespace Drive
variable (h : Drive p e j L R D τ x M N b F X₀ af as₀)
include h

theorem nonneg : 0 ≤ M := h.external.trans h.max

theorem continuous : Continuous X₀ := by
  rw [h.response]; exact linearMixed_continuous _ _ _ _ _ _ _ h.cont

variable (g : ResponseGate p e j L R H D) (hA : 0 ≤ A)
  (hx : ∀ t ∈ stepInterval p e, ‖X₀ t‖ ≤ A)
include g hA hx

theorem packets (ht : t ∈ stepInterval p e) :
    Packet p e (μ p) j (D^3*(A+M)) (selectRows (farFast p e j) (X₀ t).fst) ∧
    Packet p e (slowRate p e) j (D^3*(A+M)) (selectRows (farSlow j) (X₀ t).snd) := by
  have hm := h.nonneg
  have hD := g.pos
  have hb (r) (hr : r ∈ stepInterval p e) : ‖F r‖ ≤ D*(A+M) :=
    (h.total r hr).trans (mul_le_mul_of_nonneg_left (by linarith [hx r hr]) hD.le)
  have hp := mixedInverse_packets g.length g.ep g.row ht h.cont hb τ x
  have hc : 2*(D*(A+M))*(μ p 1*e/4)⁻¹ ≤ D^3*(A+M) := by
    refine (mul_le_mul_of_nonneg_left g.inv (by positivity : 0 ≤ 2*(D*(A+M)))).trans ?_
    exact (show 2*(D*(A+M))*D = 2*(D^2*(A+M)) by ring).le.trans
      (g.pow_budget (by norm_num) (add_nonneg hA hm) 2)
  rw [h.response]
  exact ⟨hp.1.mono g.ep.le hc,hp.2.mono g.ep.le hc⟩

/-- One allowance for both outer projections and all extra data. -/
def spread (p : Data) (j : ℕ) (A M b : ℝ) := rowDecay p j*(A+M)+b

omit g hx in
theorem spread_nn : 0 ≤ spread p j A M b :=
  add_nonneg (mul_nonneg (by unfold rowDecay; positivity) (add_nonneg hA h.nonneg)) h.external

omit h g hx in
theorem spread_le : rowDecay p j*M + b ≤ spread p j A M b := by
  unfold spread
  linarith [mul_nonneg (by unfold rowDecay; positivity : 0 ≤ rowDecay p j) hA]

theorem far (ht : t ∈ stepInterval p e) :
    ‖selectRows (farFast p e j) (X₀ t).fst‖ ≤ D^3*spread p j A M b ∧
    ‖selectRows (farSlow j) (X₀ t).snd‖ ≤ D^3*spread p j A M b := by
  have hp := h.packets g hA hx ht
  have hc : D^3*(A+M)/j ≤ D^3*spread p j A M b := by
    have hD := g.pos
    rw [div_eq_mul_inv,mul_assoc,mul_comm (A+M)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (inv_le_rowDecay _ g.row)
      (add_nonneg hA h.nonneg)).trans (le_add_of_nonneg_right h.external)
  exact ⟨hp.1.norm.trans hc,hp.2.norm.trans hc⟩

end Drive

end FoldManifolds
