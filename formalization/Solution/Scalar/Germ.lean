module
public import Solution.Window.Budget
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalization of the fold from the one-sided germ estimate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

theorem hasDerivAt_of_second_bound {f : ℝ → ℝ} {a C b : ℝ} (hb : 0 < b)
    (h : ∀ t : ℝ, |t| ≤ b → |f t - f 0 - a*t| ≤ C*t^2) : HasDerivAt f a 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => C*|t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))).abs.const_mul C)
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  have hi : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hj : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < b :=
    (show ∀ᶠ t : ℝ in 𝓝 0, |t| < b by simpa [Real.norm_eq_abs] using
      (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball 0 b from ball_mem_nhds _ hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hi,hj] with t ht₀ htb
  rw [smul_eq_mul, zero_add, Real.norm_eq_abs,
    show t⁻¹*(f t - f 0) - a = (f t - f 0 - a*t)/t by field_simp, abs_div,
    div_le_iff₀ (abs_pos.mpr ht₀), mul_assoc, ← sq, sq_abs]
  exact h t htb.le

theorem second_of_cubic_bound {f : ℝ → ℝ} {C b : ℝ} (hC : 0 < C) (hb : 0 < b)
    (hs : ∀ t, |t| ≤ b → ContDiffAt ℝ ∞ f t)
    (hf : f 0 = 0) (hf' : deriv f 0 = 0)
    (h : ∀ t, |t| ≤ b → |f t - t^2| ≤ C*|t|^3) : iteratedDeriv 2 f 0 = 2 := by
  have hc : ContinuousAt (iteratedDeriv 2 f) 0 := by
    have hd := (hs 0 (by simpa using hb.le)).derivWithin (m := 1) (by simp)
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (hd.derivWithin (m := 0) (by simp)).continuousAt
  by_contra hn
  let δ := |iteratedDeriv 2 f 0 - 2| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp hc δ hδ
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (lt_min hb hr) (show 0 < δ/(2*C) by positivity))
  obtain ⟨hxr,hx₃⟩ := lt_min_iff.mp hx'
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hxr
  have hcd : ContDiffOn ℝ ((1:ℕ) + 1 : ℕ∞ω) f (uIcc 0 x) := by
    rw [uIcc_of_le hx.le]
    intro t ht
    exact ((hs t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hx₁.le)).of_le
      (by simp)).contDiffWithinAt
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx.ne hcd
  rw [uIoo_of_lt hx] at ht
  rw [uIcc_of_le hx.le, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
      ((hs 0 (by simpa using hb.le)).of_le (by simp)) (left_mem_Icc.mpr hx.le),
    iteratedDeriv_one, hf, hf'] at he
  norm_num [Nat.factorial] at he
  have ha := h x (by simpa [abs_of_pos hx] using hx₁.le)
  rw [abs_of_pos hx, he, show iteratedDeriv 2 f t * x^2/2 - x^2 =
    (iteratedDeriv 2 f t - 2) * x^2/2 by ring, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hx)] at ha
  norm_num at ha
  have hb' : |iteratedDeriv 2 f t - 2| < δ := by
    have h₂ := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hx₃
    exact lt_of_mul_lt_mul_right (a := x^2)
      (by linarith [mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hx)]) (sq_nonneg _)
  have ht' := hr' (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hx₂)
  rw [Real.dist_eq] at ht'
  have ht'' := abs_sub_le (iteratedDeriv 2 f 0) (iteratedDeriv 2 f t) 2
  rw [abs_sub_comm (iteratedDeriv 2 f 0) (iteratedDeriv 2 f t)] at ht''
  unfold δ at *
  linarith

abbrev BoxPoint := ℝ × ℝ × ℝ

theorem box_norm (u v e b : ℝ) : ‖(u,v,e)‖ ≤ b ↔ |u| ≤ b ∧ |v| ≤ b ∧ |e| ≤ b := by
  simp only [Prod.norm_mk, Real.norm_eq_abs, max_le_iff]

theorem mem_cube {u v e b : ℝ} :
    (u,v,e) ∈ closedBall (0 : BoxPoint) b ↔ |u| ≤ b ∧ |v| ≤ b ∧ |e| ≤ b :=
  mem_closedBall_zero_iff.trans (box_norm _ _ _ _)

theorem Admissible.normalization {R : Reaction} (h : Admissible R) :
    R.f (0,0,0) = 0 ∧ deriv (fun a => R.f (a,0,0)) 0 = 0 ∧
      deriv (fun v => R.f (0,v,0)) 0 = -1 ∧ iteratedDeriv 2 (fun a => R.f (a,0,0)) 0 = 2 := by
  obtain ⟨b,hb,hR,C,hC,hf⟩ := h
  have hz : R.f (0,0,0) = 0 := by
    simpa using hf 0 0 0 (by simpa [box_norm] using hb.le) le_rfl
  have hu : ∀ t, |t| ≤ b → |R.f (t,0,0) - t^2| ≤ C*|t|^3 := by
    intro t ht
    simpa using hf t 0 0 (by simp [ht]) le_rfl
  have hd : deriv (fun a => R.f (a,0,0)) 0 = 0 := by
    apply HasDerivAt.deriv
    refine hasDerivAt_of_second_bound (C := C*b+1) hb (fun t ht => ?_)
    simp only [hz, sub_zero, zero_mul]
    have ht' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sq_nonneg t)) hC.le
    rw [← sq_abs t, ← pow_succ'] at ht'
    norm_num [sq_abs] at ht'
    have hu' := (abs_sub_le (R.f (t,0,0)) (t^2) 0)
    rw [sub_zero, sub_zero, abs_of_nonneg (sq_nonneg t)] at hu'
    linarith [hu t ht]
  refine ⟨hz,hd,?_,second_of_cubic_bound hC hb ?_ hz hd hu⟩
  · apply HasDerivAt.deriv
    refine hasDerivAt_of_second_bound (C := C) hb (fun t ht => ?_)
    simpa [hz] using hf 0 t 0 (by simp [ht]) le_rfl
  · intro t ht
    exact (hR (t,0,0) (by simp [ht])).1.comp t
      (by fun_prop : ContDiffAt ℝ ∞ (fun a : ℝ => (a,(0:ℝ),(0:ℝ))) t)

theorem Admissible.zero {R : Reaction} (h : Admissible R) : R.f (0,0,0) = 0 :=
  h.normalization.1

end FoldManifolds
