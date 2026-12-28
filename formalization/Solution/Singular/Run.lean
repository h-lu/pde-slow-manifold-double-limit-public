module
public import Solution.Singular.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of physical and singular states at matching and unequal times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

structure CoupledRun (z : Corridor q) (a r D₀ ι R c A e : ℝ) (n : ℕ) (w₀ : W)
    (Y Z : Path) (t u T : ℝ) : Prop where
  flight : Flight z a r D₀ ι e n Y t u
  branch : RegularBranch q n a R w₀ T Z
  room : LagRoom q R c
  sweep : SweepRoom q D₀ a r R c
  time : SweepTime q a c e
  price : 0 < A
  early : ∀ s ∈ Icc 0 (8*a/e), ‖Y s-Z (e*s)‖ ≤ A*delay p e

namespace CoupledRun
variable (m₀ : CoupledRun z a r D₀ ι R c A e n w₀ Y Z t u T)
include m₀

theorem step : 0 < e := m₀.flight.rate
theorem age : 0 < a := m₀.flight.age
theorem at_eight : 8*a/e < u := m₀.flight.left.trans m₀.flight.exit.2
theorem positive : 0 < delay p e := m₀.step.trans_le m₀.flight.linear_delay
theorem before_five : 0 ≤ 5*a/e := div_nonneg (by linarith [m₀.age]) m₀.step.le

theorem gap_bound (hs : s ∈ Icc (4*a/e) u) (hw : footCL w ∈ slowPatch q.block.V₁ q.block.Z)
    (he : q.block.foot n w = w) :
    ‖Y s-w‖ ≤ q.gapGain*e+(q.block.C+1)*(|aMean (Y s)-aMean w|+‖(Y s).snd-w.snd‖) := by
  have h := m₀.flight
  have hh := q.block.foot_diff n (h.label_mem m₀.sweep.toCaptureRoom (h.late_mem hs)) hw
  rw [he] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hh)
  rw [q.block.gap_dist]
  exact h.gap_small m₀.sweep.toCaptureRoom m₀.time.decay hs

theorem late_source (hs : s ∈ Icc (5*a/e) u) (hT : e*s ≤ T) :
    ‖e • slowInput p n e (Y s) - e • slowInput p n 0 (retime e Z s)‖ ≤
      e*(q.sourcePrice*delay p e+q.lagCost*meanDistance Y (retime e Z) s+
        q.lagCost*‖(Y s).snd-(retime e Z s).snd‖) := by
  have h := m₀.flight
  have hi := h.mid hs
  have ht : e*s ∈ Icc 0 T := ⟨mul_nonneg m₀.step.le (m₀.before_five.trans hs.1),hT⟩
  have hb := m₀.gap_bound hi (m₀.branch.label_mem ht) (m₀.branch.attached ht)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg m₀.step.le]
  apply mul_le_mul_of_nonneg_left _ m₀.step.le
  refine (q.domain.slow_comparison ⟨m₀.step.le,h.small_e⟩
    (h.region _ (h.late_mem hi)) (m₀.branch.region _ ht) n).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (compositionLip_nonneg _ _ _ _))).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.linear_delay q.sourcePrice_nn
  unfold retime meanDistance PreparedModel.lagCost
  dsimp only
  linarith only [show q.sourcePrice*e = compositionBound p q.b q.C q.l*e +
    compositionLip p q.b q.C q.l*(q.gapGain*e) by unfold PreparedModel.sourcePrice; ring,hh]

theorem lag (hs : s ∈ Icc (5*a/e) u) (hT : e*s ≤ T) :
    ‖(Y s).snd-(Z (e*s)).snd‖ ≤ q.slowPrice A c*delay p e := by
  have hh := m₀.flight.fit m₀.sweep m₀.room m₀.time hs
  have hk := m₀.branch.fit m₀.step hh.cost hs.1 hT
  have h₀ := m₀.before_five
  have hm := m₀.flight.physical.slow_input.restrict h₀ hs.1 hs.2
  have hr := (m₀.branch.scaled m₀.step (h₀.trans hs.1) hT).restrict h₀ hs.1 le_rfl
  have htime : e*(s-5*a/e) ≤ 2*p.b :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ h₀) m₀.step.le).trans
      (hT.trans m₀.branch.times.2.le)
  have hi := hh.slow_feedback hk (hm.sub hr)
    (fun j => mul_nonneg m₀.step.le (μ_nonneg p j)) q.lagCost_nn
    (mul_nonneg q.sourcePrice_nn m₀.positive.le) htime m₀.room.feedback
    (fun _ hv => m₀.late_source (Icc_subset_Icc_right hs.2 hv)
      ((mul_le_mul_of_nonneg_left hv.2 m₀.step.le).trans hT)) (right_mem_Icc.mpr hs.1)
  have hb := (WithLp.norm_snd_le _ _).trans (m₀.early _ ⟨h₀,
    div_le_div_of_nonneg_right (by linarith [m₀.age]) m₀.step.le⟩)
  rw [slow_sub] at hb
  refine hi.trans ?_
  unfold PreparedModel.slowPrice retime
  rw [mul_assoc (2*Real.exp _),add_mul (A : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add hb (le_of_eq (by ring))

end CoupledRun

end FoldManifolds
