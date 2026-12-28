module
public import Solution.Prefix.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive selection of every increment with the exact zero-data convention
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e τ x C E₀ : ℝ} {v : X} {Z : Path} {Y : ℕ → Path}

def partialPath (Z : Path) (Y : ℕ → Path) (j : ℕ) : Path := Z + ∑ i ∈ Finset.range j, Y i

def Increments (p : Data) (n : ℕ) (e τ : ℝ) (v : X) (Z : Path) (Y : ℕ → Path) :=
  ∀ j, if J p e ≤ j ∧ keeps n j then
    let prob := Mixed p n e τ j (v j) (partialPath Z Y j)
    prob (Y j) ∧ (∀ Y', prob Y' → EqOn Y' (Y j) (stepInterval p e)) ∧
      (v j = 0 → Y j = 0)
    else Y j = 0

@[simp] theorem partialPath_zero (Z : Path) (Y : ℕ → Path) : partialPath Z Y 0 = Z := by
  simp [partialPath]

theorem partialPath_succ (Z : Path) (Y : ℕ → Path) (j : ℕ) :
    partialPath Z Y (j+1) = partialPath Z Y j + Y j := by
  simp [partialPath,Finset.sum_range_succ,add_assoc]

theorem Increments.extended (h : Increments p n e τ v Z Y)
    (hz : Extended p n e (past p e) (last p e) Z) (j : ℕ) :
    Extended p n e (past p e) (last p e) (partialPath Z Y j) := by
  induction j with
  | zero => rwa [partialPath_zero]
  | succ j ih =>
    rw [partialPath_succ]
    have hj := h j
    split at hj
    · exact hj.1.extend ih
    · rwa [hj,add_zero]

def chooseIncrement (p : Data) (n : ℕ) (e τ : ℝ) (v : X) (j : ℕ) (Z : Path) : Path :=
  if J p e ≤ j ∧ keeps n j ∧ v j ≠ 0 then
    Classical.epsilon (Mixed p n e τ j (v j) Z)
  else 0

def buildPath (p : Data) (n : ℕ) (e τ : ℝ) (v : X) (Z : Path) : ℕ → Path
  | 0 => Z
  | j+1 => let B := buildPath p n e τ v Z j
           B + chooseIncrement p n e τ v j B

def increments (p : Data) (n : ℕ) (e τ : ℝ) (v : X) (Z : Path) (j : ℕ) :=
  chooseIncrement p n e τ v j (buildPath p n e τ v Z j)

theorem buildPath_eq (p : Data) (n : ℕ) (e τ : ℝ) (v : X) (Z : Path) (j : ℕ) :
    buildPath p n e τ v Z j = partialPath Z (increments p n e τ v Z) j := by
  induction j with
  | zero => rw [partialPath_zero,buildPath]
  | succ j ih => rw [buildPath,partialPath_succ,← ih]; rfl

theorem OneStep.increments (h : OneStep p n e E₀ C) (hτ : τ ∈ Icc 0 (horizon p e))
    (hz : Extended p n e (past p e) (last p e) Z) (v : X) :
    Increments p n e τ v Z (FoldManifolds.increments p n e τ v Z) := by
  let Y := FoldManifolds.increments p n e τ v Z
  intro j
  have he (i : ℕ) : Y i = chooseIncrement p n e τ v i (partialPath Z Y i) := by
    unfold Y FoldManifolds.increments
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
      obtain ⟨V,hV,hu,_⟩ := h τ hτ j hj.1 hj.2 _ hv.continuous (fun _ ht => hv.fluc ht) (v j)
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


end FoldManifolds
