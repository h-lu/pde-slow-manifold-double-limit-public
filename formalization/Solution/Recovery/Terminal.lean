module
public import Solution.Recovery.Gap
public import Solution.JetSum.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low terminal data are preserved by all increments above the first threshold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {a d P₀ : ℝ}

theorem lowRows.sub {a b c d : E} (h : lowRows p e R a b) (h' : lowRows p e R c d) :
    lowRows p e R (a-c) (b-d) := by
  intro j
  simp only [WithLp.sub_fst,WithLp.sub_snd,lp.coeFn_sub,Pi.sub_apply]
  exact ⟨fun hj => congrArg₂ (·-·) ((h j).1 hj) ((h' j).1 hj),
    fun hj => congrArg₂ (·-·) ((h j).2 hj) ((h' j).2 hj)⟩

theorem WideSteps.terminal_step (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
    (he : 0 ≤ e) (j : ℕ) :
    lowRows p e (firstRate p e) (readStep n f j x (last p e)) 0 := by
  by_cases hj : J p e ≤ j ∧ keeps n j
  · have hu : firstRate p e ≤ slowRate p e j := mul_le_mul_of_nonneg_left (μ_mono p hj.1) he
    intro i
    obtain ⟨ha,hb⟩ := (hf.mixed hx hj).data.2 i
    constructor
    · intro hi
      have h₁ : fastGap p e j i < 0 := sub_neg.mpr (hi.trans_le hu)
      rw [edgeFast,edge,ite_eq_right (not_le.mpr h₁)] at ha
      exact ha
    · intro hi
      have h₁ : slowGap p e j i < 0 := sub_neg.mpr (hi.trans_le hu)
      have h₂ : i ≠ j := by rintro rfl; exact (lt_irrefl _ (hi.trans_le hu))
      rw [edgeSlow,edge,ite_eq_right (not_le.mpr h₁)] at hb
      exact hb h₂
  · rw [hf.inactive hx hj]
    exact fun _ => ⟨fun _ => rfl,fun _ => rfl⟩

theorem WideSteps.terminal_low (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
    (he : 0 ≤ e) (j : ℕ) :
    lowRows p e (firstRate p e) (started p n e f x.snd (last p e))
      (readPrefix p n e f j x (last p e)) := by
  induction j with
  | zero =>
    rw [readPrefix_zero]
    exact fun _ => ⟨fun _ => rfl,fun _ => rfl⟩
  | succ j ih =>
    rw [readPrefix_succ,Pi.add_apply]
    intro i
    have hb := hf.terminal_step hx he j i
    simp only [WithLp.add_fst,WithLp.add_snd,lp.coeFn_add,Pi.add_apply]
    constructor
    · intro hi
      rw [(ih i).1 hi, (hb.1 hi)]
      exact (add_zero _).symm
    · intro hi
      rw [(ih i).2 hi, (hb.2 hi)]
      exact (add_zero _).symm

theorem CutDomain.forward_depend (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hY : Extended p n e (past p e) (last p e) Y)
    (hZ : Extended p n e (past p e) (last p e) Z)
    (hτ : τ ∈ stepInterval p e) (ht : t ∈ Icc τ (last p e)) :
    ‖Y t - Z t‖ ≤ flowCost p l b C e * ‖Y τ - Z τ‖ := by
  have ht' : t ∈ stepInterval p e := ⟨hτ.1.trans ht.1,ht.2⟩
  have hu := (hY.evolution.difference hZ.evolution).restrict hτ.1 hτ.2 le_rfl
  refine (hu.gain he.1.le h.lip_nonneg (fun r hr => ?_) ht).trans
    (mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hτ.1 t) h.lip_nonneg)) (h.le_cost ht'))
      (norm_nonneg _))
  have hi := h.lipschitz he (show r ∈ stepInterval p e from ⟨hτ.1.trans hr.1,hr.2⟩)
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩ n (Y r) (Z r)
  rwa [obs_self,obs_self] at hi

def activeCost (p : Data) (l : ℕ) (b C e : ℝ) :=
  seedRecovery p e (forceLip p l b C) * flowCost p l b C e

theorem activeCost_nn (p : Data) (l : ℕ) (b C e : ℝ) : 0 ≤ activeCost p l b C e :=
  mul_nonneg (Real.sqrt_nonneg _) (flowCost_pos _ _ _ _ _).le

theorem ChainGate.prefix_recovery (g : ChainGate p l b C M e H N R)
    (h : CutDomain p l K b C) (hr : RootDomain p δ)
    (hs : Starter p n e A k f) (hg : EntranceData p n k) (hf : WideSteps p n e f)
    (hgap : SeedGap p e (forceLip p l b C)) (hx : x ∈ wideSet p e) (hy : y ∈ wideSet p e)
    (ht : x.fst = y.fst) (j : ℕ) :
    ‖activeLow p n e x.snd - activeLow p n e y.snd‖ ≤ activeCost p l b C e *
      ‖readPrefix p n e f j x x.fst - readPrefix p n e f j y y.fst‖ := by
  have he := g.parameter
  have hl := (hf.terminal_low hx he.1.le j).sub (hf.terminal_low hy he.1.le j)
  apply (hs.recover hg h hr he hgap hx.2 hy.2 hl).trans
  rw [activeCost,mul_assoc,← ht]
  exact mul_le_mul_of_nonneg_left (h.forward_depend he (hf.extended hx j) (hf.extended hy j)
    (wide_step hx) (right_mem_Icc.mpr hx.1.2.le)) (Real.sqrt_nonneg _)

theorem ChainGate.observation_limit (g : ChainGate p l b C M e H N R)
    (h : CutDomain p l K b C) (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    Tendsto (fun j => readPrefix p n e f j x x.fst) atTop
      (𝓝 (base n f.ψ x - meanPath p e x.fst)) := by
  rw [hf.sum _ hx,add_sub_cancel_left]
  exact partialPath_tendsto ((g.centered_series h hf hx).summable h.order) _

theorem ChainGate.active_recovery (g : ChainGate p l b C M e H N R)
    (h : CutDomain p l K b C) (hr : RootDomain p δ)
    (hs : Starter p n e A k f) (hg : EntranceData p n k) (hf : WideSteps p n e f)
    (hgap : SeedGap p e (forceLip p l b C)) (hx : x ∈ wideSet p e) (hy : y ∈ wideSet p e)
    (ht : x.fst = y.fst) :
    ‖activeLow p n e x.snd - activeLow p n e y.snd‖ ≤ activeCost p l b C e *
      ‖base n f.ψ x - base n f.ψ y‖ := by
  have hu := ((g.observation_limit h hf hx).sub (g.observation_limit h hf hy)).norm.const_mul
    (activeCost p l b C e)
  rw [show meanPath p e x.fst = meanPath p e y.fst by rw [ht],
    sub_sub_sub_cancel_right] at hu
  exact ge_of_tendsto hu (Eventually.of_forall fun j =>
    g.prefix_recovery h hr hs hg hf hgap hx hy ht j)

end FoldManifolds

