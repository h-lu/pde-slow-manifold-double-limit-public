module
public import Solution.History.Bootstrap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform C³ regularity of the Lyapunov–Perron graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {Y L σ M B : ℝ} {S : Set D} {x z : D} {k : ℕ}
  {F : Phase × D → Phase} {u : D → History}

def pastField (p : Data) (Y σ : ℝ) (F : Phase × D → Phase) (x : D) :=
  pastGraph p Y σ (fun w => F (w,x)) x.fst

def pastGraphBound (Y σ L M : ℝ) :=
  Y + ‖ContinuousLinearMap.snd ℝ ℝ X‖ * pastScale σ L M 3

namespace SmoothPast
variable (h : SmoothPast p Y L σ M S F)
include h

theorem graph_jet (hy : 0 ≤ Y) :
    UniformJet S 3 (pastGraphBound Y σ L M) (pastField p Y σ F) := by
  let v := fun x : D => pastOrbit p Y σ x.fst (fun w => F (w,x))
  have hv : SolvesPast p Y σ S F v := fun _ hx => (h.force _ hx).orbit _
  let T := ContinuousLinearMap.snd ℝ ℝ X
  have hc := (linearCost_nonneg h.range.pos h.lip.2 zero_le_one h.jets.nn).trans
    (pastScale_step h.range.pos h.lip.2 h.jets.nn 3).1
  have he : 0 ≤ ‖T‖ * pastScale σ L M 3 := by positivity
  have hn : 0 ≤ pastGraphBound Y σ L M := add_nonneg hy he
  refine HistJet.succ (k := 2) (A := fun x _ => T.comp (pastDerivative v x 0))
    h.convex hn (fun x hx => ?_) (fun x hx _ => T.hasFDerivAt.comp x ((h.derivative hv hx).1 0))
    (fun d => ?_)
  · exact (HistBound.const le_rfl (pastField p Y σ F x)).mono le_rfl
      (((h.force x hx).graph_norm _).trans (le_add_of_nonneg_right he))
  · have hd := ((h.bootstrap hv (k := 3) le_rfl 2 (by decide) d).eval).map T
    rw [zero_add]
    exact hd.mono le_rfl (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hy) (norm_nonneg _))

theorem graph_smooth (hy : 0 ≤ Y) (hx : x ∈ S) :
    Smooth3 (pastGraphBound Y σ L M) (pastField p Y σ F) x :=
  (h.graph_jet hy).smooth h.open_set h.convex hx

end SmoothPast

end FoldManifolds

