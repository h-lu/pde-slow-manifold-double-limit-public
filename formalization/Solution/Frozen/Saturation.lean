module
public import Solution.History.SmoothGraph
public import Solution.Window.Budget
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A smooth saturation with unit derivative bound and a strictly prescribed range
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


structure Saturation (A B : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  jets : ∀ k, ∃ M, JetBounds univ k M f
  slope : ∀ x, |deriv f x| ≤ 1
  size : ∀ x, |f x| ≤ B
  fix : ∀ x, |x| ≤ A → f x = x

theorem exists_saturation {A B : ℝ} (ha : 0 < A) (hb : A < B) :
    ∃ f, Saturation A B f := by
  have hp : 0 < B := ha.trans hb
  let g := fun x : ℝ => Real.smoothTransition ((B^2-x^2)/(B^2-A^2))
  have h₀ : 0 < B^2-A^2 := by nlinarith
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => (B^2-x^2)/(B^2-A^2)) by fun_prop)
  have hc := hg.continuous
  have h1 (x) (hx : |x| ≤ A) : g x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ h₀).mpr (by nlinarith [sq_abs x,pow_le_pow_left₀ (abs_nonneg x) hx 2]))
  have h2 (x) (hx : B ≤ |x|) : g x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs x]) h₀.le)
  have h3 (x) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g x from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hs : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -B) (b := B))
    intro x hx
    exact h2 x (le_of_not_gt fun h => hx (abs_le.mp h.le))
  let f := fun x => ∫ t in (0:ℝ)..x, g t
  have hd (x) : HasDerivAt f (g x) x := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : deriv f = g := funext fun x => (hd x).deriv
  have hf : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he.symm ▸ hg⟩
  have h4 (x) : |f x| ≤ |x| := by
    simpa [f] using (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
      (b := x) (f := g) (C := 1) (fun t _ => h3 t))
  have h5 (x y : ℝ) (hz : ∀ t ∈ uIcc y x, B ≤ |t|) : f x = f y := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 y)
      (hc.intervalIntegrable y x)
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))
      (show EqOn g (fun _ => 0) (uIcc y x) from fun t ht => h2 t (hz t ht))] at hh
    simpa [f] using hh.symm
  have h6 (x) : |f x| ≤ B := by
    rcases le_total x (-B) with hx|hx
    · rw [h5 x (-B) (by
        rw [uIcc_of_ge hx]; exact fun t ht => le_trans (by linarith [ht.2]) (neg_le_abs t))]
      simpa [abs_of_pos hp] using h4 (-B)
    rcases le_total B x with hx'|hx'
    · rw [h5 x B (by
        rw [uIcc_of_le hx']; exact fun t ht => ht.1.trans (le_abs_self _))]
      simpa [abs_of_pos hp] using h4 B
    exact (h4 x).trans (abs_le.mpr ⟨hx,hx'⟩)
  refine ⟨f,hf,fun k => ?_,fun x => by rw [he,← Real.norm_eq_abs]; exact h3 x,h6,fun x hx => ?_⟩
  · obtain ⟨M,hm,hk⟩ := hs.exists_bound_iteratedFDeriv hg k
    refine ⟨B+M,add_nonneg hp.le hm,fun _ _ => hf.contDiffAt.of_le (by simp),fun x _ i hi => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (h6 x).trans (le_add_of_nonneg_right hm)
    | succ i =>
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',he,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hk i (by omega) x).trans (le_add_of_nonneg_left hp.le)
  · have hh : EqOn g (fun _ => 1) (uIcc 0 x) := by
      intro t ht
      apply h1 t
      exact abs_le.mpr ((uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-A) A by constructor <;> linarith)
        (abs_le.mp hx)) ht)
    simpa [f] using intervalIntegral.integral_congr (μ := volume) hh

end FoldManifolds
