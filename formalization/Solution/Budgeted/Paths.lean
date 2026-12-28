module
public import Solution.Continuation.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth prefix paths built from the mixed problems at fixed B
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

theorem ForceJets.band_increments (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R)
    (hτ : τ ∈ stepInterval p e) (hz : Extended p n e (past p e) (last p e) Z) (v : X) :
    Increments p n e τ v Z (increments p n e τ v Z) := by
  let Y := increments p n e τ v Z
  intro j
  have he (i : ℕ) : Y i = chooseIncrement p n e τ v i (partialPath Z Y i) := by
    unfold Y increments
    rw [buildPath_eq]
    rfl
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hb (i : ℕ) (hi : i ≤ j) :
        Extended p n e (past p e) (last p e) (partialPath Z Y i) := by
      induction i with
      | zero => rwa [partialPath_zero]
      | succ i hi' =>
        rw [partialPath_succ]
        have h₁ := ih i hi
        split at h₁
        · exact h₁.1.extend (hi' (by omega))
        · rw [show Y i = 0 from h₁,add_zero]; exact hi' (by omega)
    split
    next hj =>
      have hv := hb j le_rfl
      obtain ⟨V,hV,hu⟩ := (g.test j hj.1 n hj.2).solve h g.parameter
        (g.column j hj.1).toBandGate hj.2 hτ hv.continuous (fun _ ht => hv.fluc ht) (v j)
      have hz' (h₀ : v j = 0) : Y j = 0 := by rw [he]; simp [chooseIncrement,h₀]
      have hm : Mixed p n e τ j (v j) (partialPath Z Y j) (Y j) := by
        by_cases h₀ : v j = 0
        · rw [hz' h₀,h₀]; rw [h₀] at hV; exact hV.zero
        · rw [he,chooseIncrement,ite_eq_left ⟨hj.1,hj.2,h₀⟩]
          exact Classical.epsilon_spec ⟨V,hV⟩
      exact ⟨hm,fun _ hh => (hu _ hh).trans (hu _ hm).symm,hz'⟩
    next hj =>
      change Y j = 0
      rw [he,chooseIncrement,ite_eq_right (fun ht => hj ⟨ht.1,ht.2.1⟩)]


theorem BandChain.wideSteps (g : BandChain p l b C M e H N R) (h : ForceJets p l K b C M)
    (hf : Starter p n e A k f) :
    WideSteps p n e (extendStart p e (withLabels p e (assemble p n e f))) := by
  let a := withLabels p e (assemble p n e f)
  refine ⟨fun _ hw => (hf.extend.lift hw).1,?_,?_⟩
  · intro x hx j
    have hy := h.band_increments g (wide_step hx) (hf.lift hx.2).1 (activeHigh p n e x) j
    by_cases hj : J p e ≤ j ∧ keeps n j
    · rw [ite_eq_left hj] at hy ⊢
      have hp := extendStart.prefix p e a (par x.fst (clip n x.snd)) j
      exact ⟨hy.1.change_path hp,fun Y hY => hy.2.1 Y (hY.change_path hp.symm),hy.2.2⟩
    rw [ite_eq_right hj] at hy ⊢
    exact hy
  · intro x hx
    change _ = _ + (reflected _ _ (started p n e f x.snd) x.fst + _ + _)
    rw [reflected_same (wide_step hx)]
    rfl

namespace WideSteps
variable (hf : WideSteps p n e f) (hs : StartSmooth p n e f)
  (h : ForceJets p l K b C M) (g : BandChain p l b C M e H N R) (hx : x ∈ wideSet p e)
include hf hs h g hx

theorem band_smooth (j : ℕ) : ContDiffAt ℝ 1 (fun z => pathOf p e (readPrefix p n e f j z)) x := by
  induction j with
  | zero => simp only [readPrefix_zero]; exact hs.paths hf hx
  | succ j ih =>
    have hc : ContDiffAt ℝ 1 (fun z => pathOf p e (readStep n f j z)) x := by
      by_cases hj : J p e ≤ j ∧ keeps n j
      · have hl : ContDiffAt ℝ 1 (⇑(coeffCL j ∘L activeHigh p n e)) x :=
          (coeffCL j ∘L activeHigh p n e).contDiff.contDiffAt
        refine h.band_increment_smooth g.parameter (g.column j hj.1).toBandGate
          (n := n) (T := ⇑timeCL) (W₀ := readStep n f j) timeCL.contDiff.contDiffAt hl ih ?_ ?_ ?_
          ?_ (g.test _ hj.1 n hj.2) hj.2
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using (hf.extended hz j).continuous
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using wide_step hz
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using hf.mixed hz hj
        · filter_upwards [(wide_open p e).eventually_mem hx] with z hz using
            fun _ ht => (hf.extended hz j).fluc ht
      refine (contDiffAt_const (c := pathOf p e 0)).congr_of_eventuallyEq ?_
      filter_upwards [(wide_open p e).eventually_mem hx] with z hz
      rw [hf.inactive hz hj]
    refine (ih.add hc).congr_of_eventuallyEq ?_
    filter_upwards [(wide_open p e).eventually_mem hx] with z hz
    rw [readPrefix_succ]
    exact pathOf_add (hf.extended hz j).continuous (hf.continuous hz j)

end WideSteps



end FoldManifolds
