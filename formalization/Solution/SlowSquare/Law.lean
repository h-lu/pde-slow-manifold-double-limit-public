module
public import Solution.WeakFlux.Transfer
public import Solution.Alignment.Clock
public import Solution.Threshold.Flat
public import Solution.Launch.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow equation of a flat feedback pair
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

def sPart (Y : Path) (t : ℝ) := (Y t).snd
def restoreSlow (p : Data) (e : ℝ) (x : ℝ → X) (t : ℝ) := flat (clock p e t) + x t
def feedback (p : Data) (n : ℕ) (e a : ℝ) (x : ℝ → X) (t : ℝ) :=
  slowProduct p n a (restoreSlow p e x t) (restoreSlow p e x t)
def slowWidth (p : Data) := 1+2*p.b+2*p.d
def feedbackLip (p : Data) (a : ℝ) := a*productScale p*(2*slowWidth p)

/-- The coefficient a already includes the time scale ε. -/
structure SlowBox (p : Data) (e a : ℝ) : Prop where
  hh : 1/2 < p.h
  hL : 0 < p.L
  cut : Cutoff p.χ
  hd : 0 < p.d
  he : e ∈ Ioc 0 p.b
  one : e ≤ 1
  ha : 0 ≤ a
  law : ∀ u v, e*p.R.g (u,v,e) = a*v^2
  small : feedbackLip p a*stepLength p e ≤ 1/4
  room : stepLength p e*(a*productScale p*slowWidth p*slowWidth p) ≤ p.d/4

theorem flat_feedback (h : p.R = flatReaction p.B b) (e u v : ℝ) :
    e*p.R.g (u,v,e) = e*flatCoefficient p.B b e*v^2 := by
  simp [h,flatReaction,withFeedback,flatCoefficient,mul_assoc]

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem mode_value (w : E) (j : ℕ) :
    e * mode p p.R.g e w j = a * mulX p w.snd w.snd j := by
  rw [mulX_apply p h.hh h.hL,mode,productCoeff]
  have he (t : ℝ) : e*(atField p p.R.g e w t*basis p j t) =
      a*(field p w.snd t * field p w.snd t * basis p j t) := by
    rw [← mul_assoc,atField,h.law,sq,mul_assoc]
  simp only [mul_left_comm e ((q p j)^(p.h/2)),mul_left_comm a ((q p j)^(p.h/2)),
    ← mul_div_assoc,← intervalIntegral.integral_const_mul,he]

theorem force (hw : extendedRhs p n e t (Y t) (F t)) :
    (F t).snd = slowProduct p n a (cutPoint p e t (Y t)).snd (cutPoint p e t (Y t)).snd := by
  apply eq_of_coords
  intro j
  rw [(hw.2 j).2,slowProduct,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,P_apply,Q_apply]
  by_cases hj : j = 0
  · simp [hj]
  by_cases hn : keeps n j <;> simp only [slow,ite_eq_right hj,hn,ite_true,ite_false,
    h.mode_value,mul_zero]

end SlowBox

end FoldManifolds

