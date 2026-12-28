module
public import Solution.Rows.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forced scalar integral estimates in either time direction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {l u k a τ t L B z C : ℝ} {f g v : ℝ → ℝ}

/-- An integrable allowance measured over the full integration interval. -/
structure Area (l u B : ℝ) (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Icc l u)
  nn : ∀ t ∈ Icc l u, 0 ≤ g t
  cost : (∫ t in l..u, g t) ≤ B

namespace Area

theorem restrict (h : Area l u B g) (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u) :
    (∫ r in (τ ⊓ t)..(τ ⊔ t), g r) ≤ B := by
  have h₀ := hτ.1.trans hτ.2
  exact (intervalIntegral.integral_mono_interval (le_inf hτ.1 ht.1)
    inf_le_sup (sup_le hτ.2 ht.2) (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun _ hr => h.nn _ (Ioc_subset_Icc_self hr)))
      ((h.cont.mono (by rw [uIcc_of_le h₀])).intervalIntegrable)).trans h.cost

theorem mono (h : Area l u B g) (hb : B ≤ C) : Area l u C g :=
  ⟨h.cont,h.nn,h.cost.trans hb⟩

theorem constant (h : 0 ≤ a) (l u : ℝ) : Area l u ((u-l)*a) (fun _ => a) :=
  ⟨continuousOn_const,fun _ _ => h, by rw [intervalIntegral.integral_const,smul_eq_mul]⟩

theorem add (h : Area l u B g) (h' : Area l u C f) (hu : l ≤ u) :
    Area l u (B+C) (fun r => g r + f r) := by
  refine ⟨h.cont.add h'.cont,fun r hr => add_nonneg (h.nn _ hr) (h'.nn _ hr),?_⟩
  have hi : uIcc l u ⊆ Icc l u := by rw [uIcc_of_le hu]
  rw [intervalIntegral.integral_add (h.cont.mono hi).intervalIntegrable
    (h'.cont.mono hi).intervalIntegrable]
  exact add_le_add h.cost h'.cost

theorem mul (h : Area l u B g) (ha : 0 ≤ a) : Area l u (a*B) (fun r => a*g r) := by
  refine ⟨continuousOn_const.fun_mul h.cont,fun r hr => mul_nonneg ha (h.nn _ hr),?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.cost ha

theorem estimate (h : Area l u B g) (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u)
    (hf : ∀ r ∈ uIcc τ t, ‖f r‖ ≤ g r) : ‖∫ r in τ..t, f r‖ ≤ B := by
  have hi : IntervalIntegrable g volume τ t := (h.cont.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable
  have hb := h.restrict hτ ht
  rcases le_total τ t with hs|hs
  · rw [inf_eq_left.mpr hs,sup_eq_right.mpr hs] at hb
    rw [uIcc_of_le hs] at hf
    exact (intervalIntegral.norm_integral_le_of_norm_le hs
      (Eventually.of_forall fun r hr => hf r (Ioc_subset_Icc_self hr)) hi).trans hb
  · rw [inf_eq_right.mpr hs,sup_eq_left.mpr hs] at hb
    rw [uIcc_of_ge hs] at hf
    rw [intervalIntegral.integral_symm,norm_neg]
    exact (intervalIntegral.norm_integral_le_of_norm_le hs
      (Eventually.of_forall fun r hr => hf r (Ioc_subset_Icc_self hr)) hi.symm).trans hb

end Area

theorem response_forcing (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u) (hd : 0 ≤ k*(t-τ))
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hg : Area l u B g)
    (hf : ∀ r ∈ uIcc τ t, |f r| ≤ a*C*expDistance a τ r + g r) :
    |response k τ z f t| ≤ |z| + (C*expDistance a τ t + B) := by
  have h (r : ℝ) (hr : r ∈ uIcc τ t) : |Real.exp (-k*(t-r))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul,neg_nonpos]
    rcases le_total τ t with ht|ht
    · rw [uIcc_of_le ht] at hr
      rcases le_total 0 k with hk|hk
      · exact mul_nonneg hk (sub_nonneg.mpr hr.2)
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hr.1)]
    · rw [uIcc_of_ge ht] at hr
      rcases le_total k 0 with hk|hk
      · exact mul_nonneg_of_nonpos_of_nonpos hk (sub_nonpos.mpr hr.1)
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hr.2)]
  let w := fun r => a*C*expDistance a τ r
  have hw : Continuous w := by unfold w expDistance; fun_prop
  have hi := uIcc_subset_Icc hτ ht
  have h₀ (r) : 0 ≤ w r := mul_nonneg (mul_nonneg ha hC) (expDistance_pos _ _ _).le
  have hh : Area (τ ⊓ t) (τ ⊔ t) (C * expDistance a τ t) w := by
    refine ⟨hw.continuousOn,fun r _ => h₀ r,?_⟩
    have hp := norm_integral_majorant (f := w) (τ := τ) (t := t) (a := a) hC
      (fun r _ => by rw [Real.norm_eq_abs,abs_of_nonneg (h₀ r)])
    rcases le_total τ t with hs|hs
    · rw [inf_eq_left.mpr hs,sup_eq_right.mpr hs]
      exact (le_abs_self _).trans hp
    · rw [inf_eq_right.mpr hs,sup_eq_left.mpr hs]
      rw [intervalIntegral.integral_symm,norm_neg] at hp
      exact (le_abs_self _).trans hp
  have h' : Area (τ ⊓ t) (τ ⊔ t) B g := ⟨hg.cont.mono hi,fun _ hr => hg.nn _ (hi hr),
    hg.restrict hτ ht⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h _ left_mem_uIcc)
  · rw [← Real.norm_eq_abs]
    apply (hh.add h' inf_le_sup).estimate left_mem_uIcc right_mem_uIcc
    intro r hr
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h _ hr)).trans (hf _ hr)


theorem response_control (hτ : τ ∈ Icc l u) (hd : ∀ r ∈ Icc l u, 0 ≤ k*(r-τ))
    (ha : 0 ≤ a) (hL : 0 ≤ L) (haL : 2*L ≤ a) (hb : 0 ≤ B) (hg : Area l u B g)
    (hv : ContinuousOn v (Icc l u))
    (he : ∀ r ∈ Icc l u, v r = response k τ z f r)
    (hf : ∀ r ∈ Icc l u, |f r| ≤ L*|v r| + g r)
    (ht : t ∈ Icc l u) :
    |v t| ≤ 2*(|z|+B)*expDistance a τ t := by
  have hc : ContinuousOn (fun r => |v r| / expDistance a τ r) (Icc l u) :=
    hv.abs.div (by unfold expDistance; fun_prop) (fun _ _ => (expDistance_pos _ _ _).ne')
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨τ,hτ⟩ hc
  let M := |v s| / expDistance a τ s
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (expDistance_pos _ _ _).le
  have hx (r) (hr : r ∈ Icc l u) : |v r| ≤ M*expDistance a τ r :=
    (div_le_iff₀ (expDistance_pos _ _ _)).mp (hm hr)
  have hY : |v s| ≤ |z|+(M/2 * expDistance a τ s + B) := by
    rw [he s hs]
    apply response_forcing hτ hs (hd s hs) (by positivity) ha hg
    intro r hr'
    have hi := uIcc_subset_Icc hτ hs hr'
    refine (hf _ hi).trans (add_le_add (le_trans (mul_le_mul_of_nonneg_left (hx _ hi) hL) ?_)
      le_rfl)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right haL hM])
      (expDistance_pos _ _ _).le
  have hE := expDistance_pos a τ s
  have hEq : M * expDistance a τ s = |v s| := div_mul_cancel₀ _ hE.ne'
  have hS : M ≤ 2*(|z|+B) := by
    apply (le_of_mul_le_mul_right _ hE)
    linarith [le_mul_of_one_le_right (add_nonneg (abs_nonneg z) hb) (expDistance_one ha τ s)]
  exact (hx _ ht).trans (mul_le_mul_of_nonneg_right hS (expDistance_pos _ _ _).le)


end FoldManifolds
