module
public import Solution.QuadTube.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous exclusion of a first contact with either margin
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}

def quadGauge (A R : ℝ) (x : X) := max (|x 0|-A) (‖Q x‖-12*R)

theorem quadGauge_lt : quadGauge A R v < 0 ↔ |v 0| < A ∧ ‖Q v‖ < 12*R := by
  rw [quadGauge,max_lt_iff,sub_neg,sub_neg]
theorem quadGauge_le : quadGauge A R v ≤ 0 ↔ |v 0| ≤ A ∧ ‖Q v‖ ≤ 12*R := by
  rw [quadGauge,max_le_iff,sub_nonpos,sub_nonpos]

theorem QuadPrefix.inside (g : QuadPrefix p n e R A u x z f)
    (h₀ : |x (past p e) 0| - past p e < A) (hq : ‖Q (x (past p e))‖ ≤ 3*R)
    (hs : ∀ t ∈ Icc 0 u, x t 0 ≤ p.ρ) (ht : t ∈ Icc (past p e) u) :
    quadGauge A R (x t) < 0 := by
  have hp := (past_bounds p g.step.hh e).2
  have hi := abs_lt.mp (show |x (past p e) 0| < A by linarith)
  refine quadGauge_lt.mpr ⟨abs_lt.mpr ⟨g.lower hi.1 ht,?_⟩,
    (g.waves hq ht).trans_lt (by linarith [g.step.posR])⟩
  rcases le_total 0 t with h|h
  · exact (hs _ ⟨h,ht.2⟩).trans_lt ((le_max_right _ _).trans_lt g.step.top)
  · exact (g.mean_early ht h).trans_lt
      ((sub_le_sub_right (le_abs_self _) _).trans_lt h₀)

theorem QuadStep.control (h : QuadStep p e R A) (hχ : Cutoff p.χ)
    (hu : u ≤ last p e) (hy : Extended p n e (past p e) u Y)
    (hw : ∀ t ∈ Icc (past p e) u, ‖(Y t).snd‖ ≤ 2*R)
    (h₀ : |aMean (Y (past p e))| - past p e < A) (hq : ‖Q (Y (past p e)).fst‖ ≤ 3*R)
    (hs : ∀ t ∈ Icc 0 u, aMean (Y t) ≤ p.ρ) (ht : t ∈ Icc (past p e) u) :
    |aMean (Y t)| < A ∧ ‖Q (Y t).fst‖ < 12*R := by
  obtain ⟨F,hF,hr⟩ := hy
  let x := fun t => (Y t).fst
  let f := fun t => (F t).fst
  have hc : ContinuousOn (fun r => quadGauge A R (x r)) (Icc (past p e) u) :=
    (((coeffCL 0).continuous.comp_continuousOn hF.fast_heat.cont).abs.sub continuousOn_const).sup
      ((removeCL.continuous.comp_continuousOn hF.fast_heat.cont).norm.sub continuousOn_const)
  have hi : quadGauge A R (x (past p e)) < 0 := by
    refine quadGauge_lt.mpr ⟨?_,hq.trans_lt (by linarith [h.posR])⟩
    change |aMean _| < A
    linarith [(past_bounds p h.hh e).2]
  apply quadGauge_lt.mp
  by_contra! hh
  obtain ⟨s,hs₀,hfirst⟩ := exists_first (hc.mono (Icc_subset_Icc_right ht.2)) hi hh ht.1
  have hs₁ := hs₀.2.trans ht.2
  have hi' : Icc (past p e) s ⊆ Icc (past p e) u := Icc_subset_Icc_right hs₁
  have hb (r) (hr : r ∈ Icc (past p e) s) := quadGauge_le.mp (hfirst.closed_le hr)
  have hg : QuadPrefix p n e R A s x (sPart Y) f := by
    refine ⟨h,hs₁.trans hu,hF.fast_heat.restrict le_rfl hs₀.1.le hs₁,?_,hb,
      fun r ht => ⟨(hr r (hi' ht)).1.2,hw r (hi' ht)⟩⟩
    intro r ht
    obtain ⟨h₁,h₂⟩ := hb r ht
    exact h.toQuadCase.force_at _ (hr r (hi' ht)).2 hχ (by linarith [h.posR,h.margin])
      ((norm_by_mean _).trans ((add_le_add h₁ h₂).trans h.height_gap.le))
      ((hw r (hi' ht)).trans h.margin.le)
  exact (hg.inside h₀ hq (fun r hr => hs r (Icc_subset_Icc_right hs₁ hr))
    (right_mem_Icc.mpr hs₀.1.le)).ne hfirst.2.1

end FoldManifolds
