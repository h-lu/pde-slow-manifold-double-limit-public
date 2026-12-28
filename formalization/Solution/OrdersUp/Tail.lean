module
public import Solution.OrdersUp.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncation rates from the higher energies
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}

theorem Rise.tail (h : Rise p d D₀ x) (hπ : p.L = Real.pi) (hn : 0 < n) :
    ‖x - P n x‖ ≤ (1+D₀) / (n:ℝ)^d := by
  have hD := h.nn
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine le_trans ?_ (show D₀ ≤ (1+D₀)^2 by nlinarith)
  refine le_of_tendsto ((hasSum_sq (x-P n x)).tendsto_sum_nat.mul_const (((n:ℝ)^d)^2)) ?_
  refine Eventually.of_forall fun r => le_trans ?_ (h (Finset.range r))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [lp.coeFn_sub,Pi.sub_apply,P_apply]
  split
  · rw [sub_self,zero_pow (by decide),zero_mul]
    exact mul_nonneg (pow_nonneg (q_pos _ _).le _) (sq_nonneg _)
  next hj =>
    rw [sub_zero,mul_comm,← pow_mul,Nat.mul_comm,pow_mul]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (sq_nonneg _)
    rw [← μ_pi p hπ]
    exact (μ_mono p (not_lt.mp fun h' => hj (.inr h'))).trans
      (le_add_of_nonneg_left zero_le_one)

theorem Rise.project (h : Rise p d D₀ x) (n : ℕ) : Rise p d D₀ (P n x) := by
  apply h.contract
  intro j
  rw [P_apply]
  split <;> simp

theorem Rise.cut (h : Rise p d D₀ x) (hc : Cutoff p.χ) :
    Rise p d D₀ (FoldManifolds.cut p x) := h.contract (abs_cut_le p hc _)

structure UpPair (p : Data) (d : ℕ) (D₀ : ℝ) (v : E) : Prop where
  fast : Rise p d D₀ v.fst
  slow : Rise p d D₀ v.snd

theorem UpPair.initial (p : Data) (v : E) : UpPair p 0 (‖v‖^2) v :=
  ⟨(rise_zero p v.fst).mono (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ _) _),
    (rise_zero p v.snd).mono (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ _) _)⟩

theorem UpPair.mono (h : UpPair p d D₀ v) (hu : D₀ ≤ D₁) : UpPair p d D₁ v :=
  ⟨h.fast.mono hu,h.slow.mono hu⟩

theorem UpPair.cut (h : UpPair p d D₀ v) (hc : Cutoff p.χ)
    (ht : |clock p e t| ≤ 2*p.b) : UpPair p d (2*((2*p.b)^2+D₀)) (cutPoint p e t v) :=
  ⟨(h.fast.cut hc).mono (by linarith [h.fast.nn,sq_nonneg (2*p.b)]),
    ((rise_flat p d _).add (h.slow.cut hc)).mono
      (by linarith [sq_le_sq.mpr (ht.trans (le_abs_self _))])⟩

end FoldManifolds

