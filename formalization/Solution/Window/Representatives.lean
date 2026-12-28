module
public import Solution.Window.SlowShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance of the entire finite trial test under the allowed change of representative
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {g : Scalar} {c : ℝ → ℝ} {e t l u a η E₀ C : ℝ} {y z : E}
  {n j : ℕ} {Y Z : Path} {A : ℝ → ℝ} {m : Frame}

namespace SlowShift
variable (h : SlowShift p g c) (hh : 1/2 < p.h) (hL : 0 < p.L)
include h hh hL

theorem rhs (hf : extendedRhs p n e t y z) : extendedRhs (replaceSlow p g) n e t y z := by
  refine ⟨h.regular hh hL hf.1,fun j => ⟨(hf.2 j).1,?_⟩⟩
  rw [show cutPoint (replaceSlow p g) e t y = cutPoint p e t y from rfl,h.slow_eq hh hL hf.1]
  exact (hf.2 j).2

theorem extended (he : Extended p n e l u Y) : Extended (replaceSlow p g) n e l u Y := by
  obtain ⟨F,hF,hf⟩ := he
  exact ⟨F,hF,fun t ht => ⟨(hf t ht).1,h.rhs hh hL (hf t ht).2⟩⟩

theorem mixed (hm : Mixed p n e t j a Z Y) : Mixed (replaceSlow p g) n e t j a Z Y := by
  obtain ⟨hx,hb,F,G,hF,hG,he,hr⟩ := hm
  exact ⟨hx,hb,F,G,hF,hG,he,fun s hs =>
    ⟨(hr s hs).1,h.rhs hh hL (hr s hs).2.1,h.rhs hh hL (hr s hs).2.2⟩⟩

theorem elliptic {v w : X} (he : Elliptic p n w v) : Elliptic (replaceSlow p g) n w v :=
  ⟨he.1,he.2.1,h.regular hh hL he.2.2.1,he.2.2.2⟩

theorem trial (ht : Trial p n e η A m) : Trial (replaceSlow p g) n e η A m := by
  refine ⟨fun w hw he => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht.1 w hw he
    exact ⟨h.extended hh hL h₁,h₂,h₃,h.elliptic hh hL h₄,h₅⟩
  · obtain ⟨hi,hv⟩ := ht.2 x hx
    refine ⟨fun j => ?_,hv⟩
    rw [show J (replaceSlow p g) e = J p e from rfl]
    have hj := hi j
    split at hj
    · next he => rw [ite_eq_left he]; exact h.mixed hh hL hj
    · next he => rw [ite_eq_right he]; exact hj

theorem step_cost (hs : StepCost p n e E₀ C) : StepCost (replaceSlow p g) n e E₀ C :=
  fun τ hτ j hj Z hz hr x Y hm => hs τ hτ j hj Z hz hr x Y (h.symm.mixed hh hL hm)

theorem finite_costs (hf : FiniteCosts p) : FiniteCosts (replaceSlow p g) := by
  obtain ⟨hb,C₀,h₀,C,hc,η,hη,ζ,hζ,hr⟩ := hf
  refine ⟨hb,C₀,h₀,C,hc,η,hη,ζ,hζ,?_⟩
  filter_upwards [hr] with r hr
  filter_upwards [hr] with e he
  refine ⟨he.1,fun n hn => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := he.2 n hn
  have h' := h.resize r
  exact ⟨h₁,h'.step_cost hh hL h₂,fun A ha ho m hm k hk m' hm' => h₃ A ha ho m
    (h'.symm.trial hh hL hm) k hk m' (h'.symm.trial hh hL hm')⟩

end SlowShift

theorem Available.original (h : Available p) (hh : 1/2 < p.h) (hL : 0 < p.L) :
    Sections p ∧ CutRange p ∧ FiniteCosts p := by
  obtain ⟨g,c,hc,he,hs,hr,hf⟩ := h.2
  have h' : SlowShift (replaceSlow p g) p.R.g c := ⟨hc,he⟩
  exact ⟨h'.sections hs,h'.cut_range hr,h'.finite_costs hh hL hf⟩

end FoldManifolds
