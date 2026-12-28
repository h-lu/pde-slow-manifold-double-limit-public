module
public import Solution.History.JetBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composition along a history with growing derivatives and bounded outer jets
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

variable {T : Set Y} {B : ℝ} {u : Y → Z} {a : V → ℝ → V →L[ℝ] Y}

def traceScale (M B : ℝ) : ℕ → ℝ
  | 0 => M + M*B
  | k+1 => M + 2^(k+1)*traceScale M B k * B

theorem traceScale_nonneg (hm : 0 ≤ M) (hb : 0 ≤ B) (k : ℕ) : 0 ≤ traceScale M B k := by
  induction k <;> rw [traceScale] <;> positivity

omit [NormedSpace ℝ V] in
theorem trace_lip (hc : Convex ℝ T) (hu : JetBounds T (k+1) M u)
    (hv : ∀ x ∈ S, ∀ t, f x t ∈ T) (hf : ∀ x ∈ S, Continuous (f x))
    (hb : 0 ≤ B) (hd : ∀ x ∈ S, ∀ z ∈ S, HistBound σ (B*‖z-x‖) (f z - f x)) :
    HistLip S σ 0 (traceScale M B 0) (fun x t => u (f x t)) := by
  have hm := hu.nn
  have hr (x) (hx : x ∈ S) : Continuous (fun t => u (f x t)) :=
    hu.cont.comp_continuous (hf x hx) (hv x hx)
  rw [traceScale]
  refine ⟨by positivity,fun x hx => ⟨hr x hx,by positivity,fun t => ?_⟩,
    fun x hx z hz => ⟨(hr z hz).sub (hr x hx),by positivity,fun t => ?_⟩⟩
  · simp only [historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one]
    exact (hu.norm_le (hv _ hx _)).trans (le_add_of_nonneg_right (by positivity))
  · rw [Pi.sub_apply,zero_add]
    refine (hu.diff hc (hv x hx t) (hv z hz t)).trans
      ((mul_le_mul_of_nonneg_left ((hd x hx z hz).bound t) hm).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm)
      (norm_nonneg _)) (historyWeight_pos _ _).le

theorem trace_jet (hs : Convex ℝ S) (hc : Convex ℝ T) (hu : JetBounds T (k+1) M u)
    (hv : ∀ x ∈ S, ∀ t, f x t ∈ T) (hf : ∀ x ∈ S, Continuous (f x))
    (hb : 0 ≤ B) (hd : ∀ x ∈ S, ∀ z ∈ S, HistBound σ (B*‖z-x‖) (f z - f x))
    (ha : ∀ x ∈ S, ∀ t, HasFDerivAt (fun z => f z t) (a x t) x)
    (hj : ∀ i : ℕ, i < k → ∀ d, HistJet S σ i σ (B*‖d‖) (fun x t => a x t d)) :
    HistJet S σ k 0 (traceScale M B k) (fun x t => u (f x t)) := by
  induction k generalizing Z with
  | zero => exact trace_lip hc hu hv hf hb hd
  | succ k ih =>
    have h₁ := ih hu.derivative (fun i hi => hj i (by omega))
    have hm := hu.nn
    have hn := traceScale_nonneg hm hb k
    rw [traceScale]
    refine HistJet.succ (A := fun x t => (fderiv ℝ u (f x t)).comp (a x t))
      hs (by positivity) (fun x hx => ?_) (fun x hx t =>
        (hu.hasFDerivAt (hv _ hx t)).comp x (ha x hx t)) (fun d => ?_)
    · refine ⟨hu.cont.comp_continuous (hf x hx) (hv x hx),by positivity,fun t => ?_⟩
      simp only [historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one]
      exact (hu.norm_le (hv _ hx _)).trans (le_add_of_nonneg_right (by positivity))
    · refine (h₁.apply (hj k (by omega) d)).mono le_rfl ?_
      rw [add_mul M,← mul_assoc]
      exact le_add_of_nonneg_left (by positivity)

end FoldManifolds
