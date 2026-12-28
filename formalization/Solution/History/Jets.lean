module
public import Solution.History.Equilibria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional Fréchet derivatives in successively larger history spaces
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

structure HistLip (S : Set V) (σ α M : ℝ) (f : V → ℝ → Y) : Prop where
  nn : 0 ≤ M
  base : ∀ x ∈ S, HistBound α M (f x)
  diff : ∀ x ∈ S, ∀ z ∈ S, HistBound (α+σ) (M*‖z-x‖) (f z-f x)

/-- Each differentiation consumes one extra weight σ. Even the top derivative
has a difference estimate in the next weight, uniform in all directions. -/
def HistJet (S : Set V) (σ : ℝ) : ℕ → ℝ → ℝ → (V → ℝ → Y) → Prop
  | 0, α, M, f => HistLip S σ α M f
  | k+1, α, M, f => HistLip S σ α M f ∧ ∃ A : V → ℝ → V →L[ℝ] Y,
      (∀ x ∈ S, ∀ t, HasFDerivAt (fun z => f z t) (A x t) x) ∧
      ∀ d, HistJet S σ k (α+σ) (M*‖d‖) (fun x t => A x t d)

omit [NormedSpace ℝ V] [NormedSpace ℝ Y] in
theorem HistLip.mono (h : HistLip S σ α M f) (ha : α ≤ β) (hm : M ≤ N) :
    HistLip S σ β N f :=
  ⟨h.nn.trans hm,fun x hx => (h.base x hx).mono ha hm,fun x hx z hz =>
    (h.diff x hx z hz).mono (add_le_add_left ha σ) (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

namespace HistJet

theorem lip (h : HistJet S σ k α M f) : HistLip S σ α M f := by
  cases k with
  | zero => exact h
  | succ => exact h.1

theorem base (h : HistJet S σ k α M f) (hx : x ∈ S) : HistBound α M (f x) :=
  h.lip.base x hx

theorem diff (h : HistJet S σ k α M f) (hx : x ∈ S) (hz : z ∈ S) :
    HistBound (α+σ) (M*‖z-x‖) (f z-f x) := h.lip.diff _ hx _ hz

theorem nn (h : HistJet S σ k α M f) : 0 ≤ M := h.lip.nn

theorem weaken (h : HistJet S σ (k+1) α M f) : HistJet S σ k α M f := by
  induction k generalizing α M f with
  | zero => exact h.lip
  | succ k ih =>
    obtain ⟨hb,A,hA,hd⟩ := h
    exact ⟨hb,A,hA,fun d => ih (hd d)⟩

theorem mono (h : HistJet S σ k α M f) (ha : α ≤ β) (hm : M ≤ N) :
    HistJet S σ k β N f := by
  induction k generalizing α β M N f with
  | zero => exact h.lip.mono ha hm
  | succ k ih =>
    obtain ⟨hb,A,hA,hd⟩ := h
    exact ⟨hb.mono ha hm,A,hA, fun d =>
      ih (hd d) (add_le_add_left ha σ) (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

theorem congr (h : HistJet S σ k α M f) (ho : IsOpen S) (he : EqOn f g S) :
    HistJet S σ k α M g := by
  have hb : HistLip S σ α M g :=
    ⟨h.nn,fun _ hx => he hx ▸ h.base hx,
      fun _ hx _ hz => by rw [← he hx,← he hz]; exact h.diff hx hz⟩
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨_,A,hA,hd⟩ := h
    refine ⟨hb,A,fun x hx t => (hA x hx t).congr_of_eventuallyEq ?_,hd⟩
    filter_upwards [ho.mem_nhds hx] with y hy using congrFun (he hy).symm t

theorem succ {A : V → ℝ → V →L[ℝ] Y} (hs : Convex ℝ S)
    (hm : 0 ≤ M) (hb : ∀ x ∈ S, HistBound α M (f x))
    (hd : ∀ x ∈ S, ∀ t, HasFDerivAt (fun z => f z t) (A x t) x)
    (ha : ∀ d, HistJet S σ k (α+σ) (M*‖d‖) (fun x t => A x t d)) :
    HistJet S σ (k+1) α M f := by
  refine ⟨⟨hm,hb,fun x hx z hz => ⟨(hb z hz).cont.sub (hb x hx).cont,
    mul_nonneg hm (norm_nonneg _),fun t => ?_⟩⟩,A,hd,ha⟩
  rw [Pi.sub_apply,mul_right_comm]
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun y => A y t) (f := fun y => f y t)
    (fun y hy => (hd y hy t).hasFDerivWithinAt) (fun y hy => ?_) hx hz
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hm (historyWeight_pos _ _).le)
  intro d
  rw [mul_right_comm]
  exact ((ha d).base hy).bound t

theorem eval (h : HistJet S σ k α M f) : HistJet S 0 k 0 M (fun x _ => f x 0) := by
  induction k generalizing α M f with
  | zero =>
    refine ⟨h.nn,fun x hx => ⟨continuous_const,h.nn,fun t => ?_⟩,
      fun x hx z hz => ⟨continuous_const,mul_nonneg h.nn (norm_nonneg _),fun t => ?_⟩⟩
    · simpa [historyWeight] using (h.base hx).bound 0
    · simpa [historyWeight] using (h.diff hx hz).bound 0
  | succ k ih =>
    have hb := (ih h.weaken).lip
    obtain ⟨_,A,hA,hd⟩ := h
    refine ⟨hb,fun x _ => A x 0,fun x hx _ => hA x hx 0,fun d => ?_⟩
    rw [zero_add]
    exact ih (hd d)

end HistJet

end FoldManifolds
