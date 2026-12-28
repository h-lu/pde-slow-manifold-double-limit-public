module
public import Solution.History.JetComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The frozen parameter and the initial mean in the history equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {Y L σ M B : ℝ} {S : Set D} {x z : D} {k : ℕ}
  {F : Phase × D → Phase} {u : D → History}

def initialMean := (ContinuousLinearMap.inl ℝ ℝ X).comp timeCL

theorem initialMean_bound (x : D) : ‖initialMean x‖ ≤ 1*‖x‖ := by
  change ‖(x.fst,(0:X))‖ ≤ _
  rw [one_mul,Prod.norm_def,norm_zero]
  exact max_le (WithLp.norm_fst_le ℝ x) (norm_nonneg _)

def fullTrace (u : D → History) (x : D) (t : ℝ) := (u x t,x)

def traceOp (F : Phase × D → Phase) (u : D → History) (x : D) (t : ℝ) :=
  fderiv ℝ F (fullTrace u x t)

def leftOp (F : Phase × D → Phase) (u : D → History) (x : D) (t : ℝ) :=
  (traceOp F u x t).comp (ContinuousLinearMap.inl ℝ Phase D)

def rightOp (F : Phase × D → Phase) (u : D → History) (x : D) (t : ℝ) :=
  (traceOp F u x t).comp (ContinuousLinearMap.inr ℝ Phase D)

theorem convex_fluctuationSlab (Y : ℝ) : Convex ℝ (fluctuationSlab Y) := by
  rw [show fluctuationSlab Y =
      (LinearMap.snd ℝ ℝ X) ⁻¹' closedBall 0 Y by
        ext x; simp [fluctuationSlab,mem_closedBall]]
  exact (convex_closedBall _ _).linear_preimage _

structure SmoothPast (p : Data) (Y L σ M : ℝ) (S : Set D) (F : Phase × D → Phase) : Prop where
  open_set : IsOpen S
  convex : Convex ℝ S
  range : WeightRange p σ σ 2
  lip : L ∈ Ico 0 σ
  force : ∀ x ∈ S, HistForce p Y L σ (fun w => F (w,x))
  jets : JetBounds (fluctuationSlab Y ×ˢ S) 4 M F
  small : ∀ y ∈ fluctuationSlab Y ×ˢ S,
    ‖(fderiv ℝ F y).comp (ContinuousLinearMap.inl ℝ Phase D)‖ ≤ L

def SolvesPast (p : Data) (Y σ : ℝ) (S : Set D) (F : Phase × D → Phase) (u : D → History) :=
  ∀ x ∈ S, PastSolution p Y σ x.fst (fun w => F (w,x)) (u x)

theorem SolvesPast.trace_mem (hu : SolvesPast p Y σ S F u) (hx : x ∈ S) (t : ℝ) : fullTrace u x t ∈ fluctuationSlab Y ×ˢ S :=
  ⟨(hu x hx).stays t,hx⟩

theorem SolvesPast.trace_cont (hu : SolvesPast p Y σ S F u) (hx : x ∈ S) : Continuous (fullTrace u x) :=
  (hu x hx).growth.cont.prodMk continuous_const

namespace SmoothPast
variable (h : SmoothPast p Y L σ M S F)
include h

theorem domain : Convex ℝ (fluctuationSlab Y ×ˢ S) :=
  (convex_fluctuationSlab _).prod h.convex

variable (hu : SolvesPast p Y σ S F u)
include hu

theorem as_equation (hx : x ∈ S) :
    HistoryEq p σ (initialMean x) (F ∘ fullTrace u x) (u x) :=
  ⟨(hu x hx).growth,⟨_,((h.force x hx).forcing (hu x hx).growth.cont
    (hu x hx).stays).mono h.range.pos.le le_rfl⟩,(hu x hx).eqn⟩

theorem difference (hx : x ∈ S) (hz : z ∈ S) :
    HistBound σ (linearCost σ L 1 M*‖z-x‖) (u z-u x) := by
  have he := (h.as_equation hu hz).sub h.range.alpha_lt (h.as_equation hu hx)
  rw [← linearCost_mul]
  refine he.bound h.range.toWeightGap h.lip.2 (by rw [← map_sub]; exact initialMean_bound _)
    (fun C hd => ⟨(h.as_equation hu hz).rhs.cont.sub (h.as_equation hu hx).rhs.cont,
      add_nonneg (mul_nonneg h.lip.1 hd.nonneg) (mul_nonneg h.jets.nn (norm_nonneg _)),
      fun t => ?_⟩)
  have hh := (hu x hx).stays t
  have h₁ := (h.force z hz).bound _ ((hu z hz).stays t) _ hh
  have h₂ := h.jets.diff h.domain (hu.trace_mem hx t)
    (show (u x t,z) ∈ fluctuationSlab Y ×ˢ S from ⟨hh,hz⟩)
  rw [show (u x t,z) - fullTrace u x t = ((0:Phase),z-x) by
    change (u x t-u x t,z-x) = _; rw [sub_self],
    Prod.norm_def ((0:Phase),z-x),norm_zero,max_eq_right (norm_nonneg _)] at h₂
  change ‖F (u z t,z) - F (u x t,x)‖ ≤ _
  rw [add_mul,mul_assoc L]
  rw [← sub_add_sub_cancel (F (u z t,z)) (F (u x t,z)) (F (u x t,x))]
  exact (norm_add_le _ _).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left (hd.bound t) h.lip.1))
    (h₂.trans (le_mul_of_one_le_right (mul_nonneg h.jets.nn (norm_nonneg _))
      (historyWeight_one h.range.pos.le _))))

theorem trace_difference (hx : x ∈ S) (hz : z ∈ S) :
    HistBound σ ((linearCost σ L 1 M+1)*‖z-x‖) (fullTrace u z - fullTrace u x) := by
  rw [add_mul,one_mul]
  exact (h.difference hu hx hz).pair (HistBound.const h.range.pos.le _)

end SmoothPast

end FoldManifolds
