module
public import Solution.Threshold.Growth
public import Solution.OrdersUp.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential scales measured in units of the last starting eigenvalue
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
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {σ θ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

def expM (p : Data) (e c : ℝ) := Real.exp (c*FoldManifolds.M p e)

theorem expM_pos (p : Data) (e c : ℝ) : 0 < expM p e c := Real.exp_pos _

theorem expM_mono (p : Data) (e : ℝ) (h : c ≤ a) : expM p e c ≤ expM p e a :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (μ_nonneg p _))

theorem expM_mul (p : Data) (e a c : ℝ) : expM p e a*expM p e c = expM p e (a+c) := by
  rw [expM,expM,expM,← Real.exp_add,add_mul]

theorem expM_pow (p : Data) (e a : ℝ) (d : ℕ) :
    expM p e a ^ d = expM p e (d*a) := by
  rw [expM,expM,← Real.exp_nat_mul,mul_assoc]

theorem expM_zero (p : Data) (e : ℝ) : expM p e 0 = 1 := by simp [expM]

theorem expM_limit (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (hσ : 0 < σ) :
    Tendsto (fun e => expM p e (-σ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simp only [expM,neg_mul,Real.exp_neg]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
    ((M_tendsto hπ (zero_lt_one.trans_le hB)).const_mul_atTop hσ))

namespace Moderate

theorem below (h : Moderate p U) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (hσ : 0 < σ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), |U e| ≤ expM p e σ := by
  have hb := zero_lt_one.trans_le hB
  filter_upwards [h 1 one_pos,(J_div_M hπ hb).eventually (ge_mem_nhds hσ),
    (M_tendsto hπ hb).eventually (eventually_gt_atTop 0)] with e he hj hm
  refine he.trans (Real.exp_le_exp.mpr ?_)
  rw [one_mul]
  exact (Nat.cast_le.mpr (Nat.sub_le (J p e) 1)).trans ((div_le_iff₀ hm).mp hj)

theorem absorb (h : Moderate p U) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (hσ : 0 < σ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), U e*expM p e (-σ) ≤ 1 := by
  filter_upwards [h.below hπ hB hσ] with e he
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans he) (expM_pos _ _ _).le).trans_eq ?_
  rw [expM_mul,add_neg_cancel,expM_zero]

theorem to_pow (h : Moderate p U) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hσ : 0 < σ) (d : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), U e*expM p e (-σ) ≤ e^d := by
  filter_upwards [(h.mul ((reciprocal hB).pow d)).absorb hπ hB hσ,self_mem_nhdsWithin]
    with e he he'
  have hp : 0 < e := he'
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv] at he
  exact (div_le_one (by positivity)).mp he

end Moderate

end FoldManifolds

