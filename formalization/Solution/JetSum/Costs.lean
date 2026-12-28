module
public import Solution.JetSum.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One exponential bound for the derivative series at every rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}

def edgeFactor (p : Data) :=
  2*seriesConstant p^2 + (2+2*futureCost p)*seriesConstant p

theorem edgeCost_bound (hL : 0 < p.L) (hb : 0 < p.b) (hN : 1 ≤ N) (hc : edgeFactor p ≤ N) :
    edgeCost p N ≤ N^8 := by
  have hn := zero_le_one.trans hN
  have hs : 0 ≤ seriesConstant p := Real.sqrt_nonneg _
  have hf := futureCost_pos hL hb
  have h₁ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ N^7)
  have h₂ := le_mul_of_one_le_right (sq_nonneg (seriesConstant p))
    (show 1 ≤ N^7 from one_le_pow₀ hN)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by decide : 2 ≤ 7))
    (by positivity : 0 ≤ futureCost p*seriesConstant p)
  unfold edgeCost edgeRate
  unfold edgeFactor at h₁
  linarith only [h₁,h₂,h₃]

theorem ChainGate.jet_cost (g : ChainGate p l b C M e H N R)
    (hc : edgeFactor p ≤ N) (hr : rowSumCost p ≤ N) (hu : columnUniform p l b C M H ≤ N) :
    tailJetCost p l b C M H N N ≤ N^396 := by
  have hn := g.initial.pos
  have h₀ := g.initial.one
  have he := edgeCost_bound g.initial.length g.initial.entry h₀ hc
  have ha : N ≤ N^8 := by simpa using pow_le_pow_right₀ h₀ (by decide : 1 ≤ 8)
  have hp : prefixJetCost p l b C M H N N ≤ N^9 := by
    have hv := mul_le_mul_of_nonneg_right (show (14:ℝ) ≤ N by linarith [g.initial.large])
      (by positivity : 0 ≤ N^8)
    unfold prefixJetCost
    linarith only [h₀,ha,hv,he,hu]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ N^384)) hp
    (by
      have := edgeCost_nn g.initial.length g.initial.entry hn
      have := g.assembly.uniform
      unfold prefixJetCost; positivity) (by positivity)
  have h₂ := pow_le_pow_right₀ h₀ (by decide : 8 ≤ 394)
  have h₃ := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ N by linarith [g.initial.large])
    (by positivity : 0 ≤ N^394)
  unfold tailJetCost
  rw [columnCost_formula]
  linarith only [he,h₁,h₂,h₃,pow_le_pow_right₀ h₀ (by decide : 395 ≤ 396)]

theorem lateTime_absorb (p : Data) (l : ℕ) (b C : ℝ) (hc : 1 ≤ c) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), lateTimeCost p l b C e ≤ Real.exp (c/e) := by
  filter_upwards [absorb_over (1+(8+2*forceBound p l b C)/(μ p 1)) hc,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with e he he'
  refine le_trans ?_ he
  rw [lateTimeCost,add_div (1:ℝ) _ e,← div_mul_eq_div_div, mul_comm (μ p 1) e]
  exact add_le_add_left ((le_div_iff₀ he'.1).mpr (by simpa using he'.2)) _

structure TailWindow (p : Data) (l : ℕ) (b C M e H N R : ℝ) : Prop where
  gate : ChainGate p l b C M e H N (2*p.r)
  first : 2 ≤ J p e
  values : N^6*sumLoss p ≤ R
  jets : tailJetCost p l b C M H N N * lateTimeCost p l b C e ≤ R

theorem ForceJets.tail_window (h : ForceJets p l K b C M)
    (hc : mixedExponent p l b C ≤ c) (hC : 400*c ≤ C₀)
    (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B)
    (hr : 2*p.r ≤ 1) (hr' : 4*stableColumn p l b C M*(2*p.r) ≤ 1/4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      TailWindow p l b C M e (strongStep p l b C) (Real.exp (c/e)) (Real.exp (C₀/e)) := by
  have h₀ := h.exponent_one.trans hc
  have h₁ : (10*(40*c)+1)/deltaH p ≤ p.B :=
    (div_le_div_of_nonneg_right (by linarith) (deltaH_pos p h.order).le).trans hB
  filter_upwards [h.chain_gate hc h₁ hb hr hr',absorb_constant (sumLoss p) h₀,
    absorb_constant (edgeFactor p) h₀,absorb_constant (rowSumCost p) h₀,
    absorb_constant (stableColumn p l b C M) h₀,lateTime_absorb p l b C h₀,
    (J_tendsto p (zero_lt_one.trans_le hb)).eventually (eventually_ge_atTop 2)]
      with e g hs he hj hu ht hk
  have hl := (lateTime_budget h.toCutDomain g.parameter.1 hk (le_refl (1:ℝ))).one
  refine ⟨g,hk,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    rw [← pow_succ]
    exact exp_power_cost g.parameter.1 7 (by norm_num; linarith)
  · refine (mul_le_mul (g.jet_cost he hj hu) ht (zero_le_one.trans hl) (by positivity)).trans ?_
    rw [← pow_succ]
    exact exp_power_cost g.parameter.1 397 (by norm_num; linarith)

end FoldManifolds
