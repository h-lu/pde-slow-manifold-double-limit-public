module
public import Solution.Comparison.Family
public import Solution.Paths.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed paths on the open strip containing both observation endpoints
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

def wideSet (p : Data) (e : ℝ) : Set D :=
  {x | x.fst ∈ Ioo (past p e) (last p e) ∧ ‖x.snd‖ < 2*p.r}

theorem wide_open (p : Data) (e : ℝ) : IsOpen (wideSet p e) :=
  (isOpen_Ioo.preimage timeCL.continuous).inter (isOpen_lt labelCL.continuous.norm continuous_const)

theorem wide_step (hx : x ∈ wideSet p e) : x.fst ∈ stepInterval p e := Ioo_subset_Icc_self hx.1

def activeHigh (p : Data) (n : ℕ) (e : ℝ) : D →L[ℝ] X :=
  extLI.toContinuousLinearMap ∘L (clipCL n - activeLow p n e) ∘L labelCL

theorem activeHigh_apply (p : Data) (n : ℕ) (e : ℝ) (x : D) :
    activeHigh p n e x = high p e (clip n x.snd) := rfl

def readPrefix (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) (x : D) :=
  prefixPath p e f (par x.fst (clip n x.snd)) j

def readStep (n : ℕ) (f : Frame) (j : ℕ) (x : D) :=
  f.inc (par x.fst (clip n x.snd)) j

theorem readPrefix_zero (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x : D) :
    readPrefix p n e f 0 x = started p n e f x.snd := by
  simp only [readPrefix,prefixPath,Finset.range_zero,Finset.sum_empty,add_zero]; rfl

theorem readPrefix_succ (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) (x : D) :
    readPrefix p n e f (j+1) x = readPrefix p n e f j x + readStep n f j x :=
  partialPath_succ (started p n e f x.snd) (fun i => readStep n f i x) j

structure WideSteps (p : Data) (n : ℕ) (e : ℝ) (f : Frame) : Prop where
  start : ∀ w : W, ‖w‖ < 2*p.r → Extended p n e (past p e) (last p e) (started p n e f w)
  paths : ∀ x ∈ wideSet p e, Increments p n e x.fst (activeHigh p n e x)
    (started p n e f x.snd) (fun j => readStep n f j x)
  sum : ∀ x ∈ wideSet p e, base n f.ψ x = meanPath p e x.fst +
    atObservation x.fst (activeHigh p n e x) (started p n e f x.snd) (fun j => readStep n f j x)

theorem CutDomain.wide_increments (h : CutDomain p l K b C) (g : ChainGate p l b C M e H N R)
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
      obtain ⟨V,hV,hu⟩ := h.mixed_solve g.parameter (g.column j hj.1).toStepGate hτ hv.continuous hj.2 (v j)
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


theorem ChainGate.wide (g : ChainGate p l b C M e H N R) (h : CutDomain p l K b C)
    (hf : Starter p n e A k f) :
    WideSteps p n e (extendStart p e (withLabels p e (assemble p n e f))) := by
  let a := withLabels p e (assemble p n e f)
  refine ⟨fun _ hw => (hf.extend.lift hw).1,?_,?_⟩
  · intro x hx j
    have hy := h.wide_increments g (wide_step hx) (hf.lift hx.2).1 (activeHigh p n e x) j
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
variable (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
include hf hx

theorem extended (j : ℕ) : Extended p n e (past p e) (last p e) (readPrefix p n e f j x) :=
  (hf.paths x hx).extended (hf.start _ hx.2) j

theorem mixed (hj : J p e ≤ j ∧ keeps n j) : Mixed p n e x.fst j (activeHigh p n e x j)
    (readPrefix p n e f j x) (readStep n f j x) := by
  have hy := hf.paths x hx j
  rw [ite_eq_left hj] at hy
  exact hy.1

theorem inactive (hj : ¬(J p e ≤ j ∧ keeps n j)) : readStep n f j x = 0 := by
  have hy := hf.paths x hx j
  rw [ite_eq_right hj] at hy
  exact hy

theorem continuous (j : ℕ) : ContinuousOn (readStep n f j x) (stepInterval p e) := by
  by_cases hj : J p e ≤ j ∧ keeps n j
  · exact (hf.mixed hx hj).continuous
  rw [hf.inactive hx hj]; exact continuousOn_const

end WideSteps

end FoldManifolds

