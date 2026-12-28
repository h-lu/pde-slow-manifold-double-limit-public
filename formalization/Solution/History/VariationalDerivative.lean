module
public import Solution.History.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A second-order remainder for the linear history solution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
  {p : Data} {L σ α B M N R : ℝ} {k : ℕ} {x z : V} {b : Phase}
  {u g : V → History} {A : V → ℝ → Phase →L[ℝ] Phase}
  {dA : V → ℝ → V →L[ℝ] Phase →L[ℝ] Phase} {dg : V → ℝ → V →L[ℝ] Phase}

structure WeightRange (p : Data) (σ α : ℝ) (k : ℕ) : Prop extends WeightGap p σ α where
  last : α + (k+1:ℝ)*σ ≤ μ p 1 - σ

namespace WeightRange
theorem step (h : WeightRange p σ α k) : WeightGap p σ (α+σ) := by
  have h₀ := h.pos
  have h₁ := h.low
  refine ⟨h₀,by linarith,?_⟩
  nlinarith [h.last,show 0 ≤ (k:ℝ)*σ by positivity]

theorem trim (h : WeightRange p σ α (k+1)) : WeightRange p σ α k := by
  refine ⟨h.toWeightGap,?_⟩
  have hh := h.last
  rw [Nat.cast_succ] at hh; linarith [h.pos]

theorem shift (h : WeightRange p σ α (k+1)) : WeightRange p σ (α+σ) k := by
  refine ⟨h.step,?_⟩
  have hh := h.last
  rw [Nat.cast_succ] at hh; linarith

end WeightRange

def variationInput (dA : V → ℝ → V →L[ℝ] Phase →L[ℝ] Phase)
    (u : V → History) (dg : V → ℝ → V →L[ℝ] Phase) (x : V) (t : ℝ) :=
  (dA x t).flip (u x t) + dg x t

theorem variationInput_bound (ha : ∀ d, HistJet S σ k (0+σ) (M*‖d‖) (fun x t => dA x t d))
    (hg : ∀ d, HistJet S σ k (α+σ) (N*‖d‖) (fun x t => dg x t d))
    (hu : HistJet S σ k α B u) (d : V) :
    HistJet S σ k (α+σ) ((2^(k+1)*M*B+N)*‖d‖) (fun x t => variationInput dA u dg x t d) := by
  have hh := (ha d).apply hu
  rw [zero_add,add_comm σ] at hh
  exact (hh.add (hg d)).mono le_rfl (le_of_eq (by ring))

theorem variation_residual (hc : Convex ℝ S) (hx : x ∈ S) (hz : z ∈ S)
    (hA : HistLip S σ 0 M A) (hg : HistLip S σ α N g) (hu : HistJet S σ k α B u)
    (h₁ : ∀ y ∈ S, ∀ t, HasFDerivAt (fun w => A w t) (dA y t) y)
    (h₂ : ∀ y ∈ S, ∀ t, HasFDerivAt (fun w => g w t) (dg y t) y)
    (ha : ∀ d, HistJet S σ k (0+σ) (M*‖d‖) (fun y t => dA y t d))
    (hd : ∀ d, HistJet S σ k (α+σ) (N*‖d‖) (fun y t => dg y t d)) :
    HistBound (α+σ+σ) ((2*M*B+N)*‖z-x‖^2)
      (histApply (A z-A x) (u z) + (g z-g x) - fun t => variationInput dA u dg x t (z-x)) := by
  have hr := HistJet.remainder hc hx hz hA.nn (fun y hy => (hA.base y hy).cont) h₁ ha
  have hs := HistJet.remainder hc hx hz hg.nn (fun y hy => (hg.base y hy).cont) h₂ hd
  have h₃ := (hA.diff x hx z hz).apply (hu.diff hx hz)
  have h₄ := hr.apply (hu.base hx)
  rw [show 0+σ+(α+σ) = α+σ+σ by ring] at h₃
  rw [show 0+σ+σ+α = α+σ+σ by ring] at h₄
  convert ((h₃.add h₄).add hs).mono le_rfl
    (show _ ≤ (2*M*B+N)*‖z-x‖^2 from le_of_eq (by ring)) using 1
  ext1 t
  simp only [histApply,variationInput,Pi.sub_apply,Pi.add_apply,sub_apply,add_apply,
    ContinuousLinearMap.flip_apply,map_sub]
  abel

theorem variation_derivative (ho : IsOpen S) (hc : Convex ℝ S) (hx : x ∈ S)
    (hw : WeightRange p σ α (k+1)) (hl : L < σ) (hlx : HistBound 0 L (A x))
    (he : ∀ y ∈ S, Variation p α (A y) b (g y) (u y))
    (hA : HistLip S σ 0 M A) (hg : HistLip S σ α N g) (hu : HistJet S σ k α B u)
    (h₁ : ∀ y ∈ S, ∀ t, HasFDerivAt (fun w => A w t) (dA y t) y)
    (h₂ : ∀ y ∈ S, ∀ t, HasFDerivAt (fun w => g w t) (dg y t) y)
    (ha : ∀ d, HistJet S σ k (0+σ) (M*‖d‖) (fun y t => dA y t d))
    (hd : ∀ d, HistJet S σ k (α+σ) (N*‖d‖) (fun y t => dg y t d)) :
    (∀ t, HasFDerivAt (fun y => u y t) (fderiv ℝ (fun y => u y t) x) x) ∧
    ∀ d, Variation p (α+σ) (A x) 0 (fun t => variationInput dA u dg x t d)
      (fun t => fderiv ℝ (fun y => u y t) x d) := by
  have hb (d : V) : ‖(0 : V →L[ℝ] Phase) d‖ ≤ 0*‖d‖ := by simp
  obtain ⟨T,hT⟩ := variation_linear hw.step hl hlx hb
    (G := variationInput dA u dg x) (fun d => (variationInput_bound ha hd hu d).base hx)
  have hr (z) (hz : z ∈ S) :
      HistBound (α+σ+σ) (linearCost σ L 0 (2*M*B+N)*‖z-x‖^2)
        (u z-u x-fun t => T t (z-x)) := by
    have hh := ((he _ hz).diff hw.alpha_lt (he _ hx)).mono (le_add_of_nonneg_right hw.pos.le)
    have ht := (hh.sub hw.step.alpha_lt (hT (z-x))).mono (le_add_of_nonneg_right hw.pos.le)
    rw [sub_self,zero_apply,sub_zero] at ht
    rw [← linearCost_mul,zero_mul]
    exact ht.bound hw.shift.step hl hlx norm_zero.le (variation_residual hc hx hz hA hg hu h₁ h₂ ha hd)
  have heq (t) := (history_derivative ho hx hr t).fderiv
  refine ⟨fun t => by rw [heq]; exact history_derivative ho hx hr t,fun d => ?_⟩
  simp_rw [heq]
  exact hT d

end FoldManifolds
