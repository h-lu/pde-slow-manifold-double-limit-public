module
public import Solution.QuadRoot.Fast
public import Solution.History.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of high entrance directions and the deviation of the root
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}

namespace QuadCase
variable (h : QuadCase p)
include h

theorem entry_high (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) (hi : i ∈ Icc (-p.h) p.h) (v₀ : W)
    (hb : 0 ≤ b) (hμ : 2 ≤ b*μ p m) :
    ‖lower p i (entryColumn p n κ₀ c v₀)‖ ≤
      2*‖P m (lower p i (ext v₀))‖ + (b+entryLoss p*‖c‖)*‖lower p i (ext v₀)‖ := by
  have ht := h.entry_change g hg hc hi v₀
  rw [lower_sub p hi.2] at ht
  rw [add_mul,← add_assoc]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ht (h.entry_cut g hg hi.2 v₀ hb hμ)).trans_eq
    (add_comm _ _))

theorem entry_bound (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) (hi : i ∈ Icc (-p.h) p.h) (v₀ : W)
    (hr : entryLoss p*‖c‖ ≤ 1) :
    ‖lower p i (entryColumn p n κ₀ c v₀)‖ ≤ 3*‖lower p i (ext v₀)‖ := by
  have ht := h.entry_change g hg hc hi v₀
  rw [lower_sub p hi.2] at ht
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (ht.trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) (h.entry_base g hg hi.2 v₀)).trans_eq ?_)
  ring

theorem entry_deviation (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) (hr : entryLoss p*‖c‖ ≤ 1) :
    ‖baseDev p n κ₀ c‖ ≤ 3*‖c‖ := by
  have hz : (0:W) ∈ ball 0 (2*p.r) := mem_ball_self (by linarith [g.radius])
  have ht := quadratic_remainder (u := baseLift p n κ₀) (A := entryColumn p n κ₀)
    (convex_ball _ _) hz (z := c) (by simpa using hc) h.loss_nn
    (fun y hy => ((baseLift_smooth hg (by simpa using hy : ‖y‖ < 2*p.r)).differentiableAt
      one_ne_zero).hasFDerivAt) (fun y hy => by
        rw [sub_zero]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.loss_nn (norm_nonneg _)) fun z => ?_
        simpa only [lower_self,norm_ext,sub_apply] using
          h.entry_change g hg (by simpa using hy : ‖y‖ < 2*p.r)
            (i := p.h) ⟨by linarith [h.hh],le_rfl⟩ z)
  rw [show baseLift p n κ₀ 0 = flat (ub p) by rw [baseLift,Function.comp_apply,clip_zero,hg.zero],
    sub_zero,sq,← mul_assoc] at ht
  have hb := h.entry_base g hg le_rfl c
  rw [lower_self,lower_self,norm_ext] at hb
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (ht.trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) hb).trans_eq ?_)
  ring

theorem entry_mean (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) (hr : entryLoss p*‖c‖ ≤ 1)
    (h₀ : clip n c = c) (h₁ : clip n v₀ = v₀) :
    |entryGap p * entryColumn p n κ₀ c v₀ 0 +
      4*inner ℝ (ext c) (lower p (-p.h) (ext v₀))| ≤
      6*‖c‖*‖lower p (-p.h) (entryColumn p n κ₀ c v₀)‖ := by
  have ht := EntryRow.mean h (h.entry_row g hg hc v₀)
  rw [initialForce,h₀,h₁,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,lp.coeFn_smul,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ext_zero_apply,mul_zero,zero_sub,
    sub_neg_eq_add,fastProduct_mean,mean_dual h.hh h.length] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by
    linarith [h.entry_deviation g hg hc hr]) (norm_nonneg _))

end QuadCase

end FoldManifolds

