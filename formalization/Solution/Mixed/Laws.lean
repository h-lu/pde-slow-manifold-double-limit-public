module
public import Solution.Mixed.Reweight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of the mixed integral formula and all shifted scalar heat equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j n : ℕ} {e τ x t : ℝ} {F Y Z : Path}

def edgeSlow (p : Data) (e : ℝ) (j k : ℕ) := edge (past p e) (last p e) (slowGap p e j k)

def MixedData (p : Data) (e τ : ℝ) (j : ℕ) (x : ℝ) (Y : Path) :=
  (Y τ).snd j = x ∧ ∀ k, (Y (edgeFast p e j k)).fst k = 0 ∧
    (k ≠ j → (Y (edgeSlow p e j k)).snd k = 0)

def ShiftHeat (p : Data) (e : ℝ) (j : ℕ) (Y F : Path) :=
  ∀ k, Heat (fastGap p e j k) (past p e) (last p e)
      (fun r => (Y r).fst k) (fun r => (F r).fst k) ∧
    Heat (slowGap p e j k) (past p e) (last p e)
      (fun r => (Y r).snd k) (fun r => (F r).snd k)

theorem mixedInverse_iff (hτ : τ ∈ stepInterval p e) (hc : Continuous F) :
    EqOn Y (mixedInverse p e τ j x F) (stepInterval p e) ↔
      MixedData p e τ j x Y ∧ ShiftHeat p e j Y F := by
  have hl := hτ.1.trans hτ.2
  have hf (k : ℕ) := (fastRow k).continuous.comp hc
  have hg (k : ℕ) := (slowRow k).continuous.comp hc
  constructor
  · intro he
    have h₁ (k : ℕ) := (response_iff_heat (x := fun t => (Y t).fst k)
      (k := fastGap p e j k) (edge_mem hl _) (hf k).continuousOn 0).mp
      (fun t ht => by rw [he ht]; exact linearMixed_fast p e τ j x ht hc k)
    have h₂ (k : ℕ) (hk : k ≠ j) := (response_iff_heat (x := fun t => (Y t).snd k)
      (k := slowGap p e j k) (edge_mem hl _) (hg k).continuousOn 0).mp (fun t ht => by
        rw [he ht,mixedInverse,linearMixed_slow p e τ j x ht hc k,ite_eq_right hk]; rfl)
    have h₃ := (response_iff_heat (x := fun t => (Y t).snd j) (k := 0) hτ (hg j).continuousOn x).mp
      (fun t ht => by rw [he ht]; exact linearMixed_at p e τ j x ht hc)
    refine ⟨⟨h₃.1,fun k => ⟨(h₁ k).1,fun hk => (h₂ k hk).1⟩⟩,
      fun k => ⟨(h₁ k).2,?_⟩⟩
    by_cases hk : k = j
    · subst k; rw [slowGap,sub_self]; exact h₃.2
    · exact (h₂ k hk).2
  · rintro ⟨hd,hh⟩ t ht
    apply pt_ext <;> refine eq_of_coords fun k => ?_
    · rw [mixedInverse,linearMixed_fast p e τ j x ht hc]
      exact (response_iff_heat (edge_mem hl _) (hf k).continuousOn _).mpr
        ⟨(hd.2 k).1,(hh k).1⟩ _ ht
    · rw [mixedInverse,linearMixed_slow p e τ j x ht hc]
      by_cases hk : k = j
      · subst k
        rw [ite_eq_left rfl]
        have h := (hh j).2
        rw [slowGap,sub_self] at h
        exact (response_iff_heat hτ (hg j).continuousOn _).mpr ⟨hd.1,h⟩ _ ht
      · rw [ite_eq_right hk]
        exact (response_iff_heat (edge_mem hl _) (hg k).continuousOn _).mpr
          ⟨(hd.2 k).2 hk,(hh k).2⟩ _ ht

theorem mixedInverse_fluc (hτ : τ ∈ stepInterval p e) (hj : 0 < j) (hn : keeps n j)
    (hc : Continuous F) (hf : ∀ r ∈ stepInterval p e, fluc n (F r)) (ht : t ∈ stepInterval p e) :
    fluc n (mixedInverse p e τ j x F t) := by
  have hl := hτ.1.trans hτ.2
  have hz (k : ℕ) (hk : k ≠ j) (hu : ∀ r ∈ stepInterval p e, (F r).snd k = 0) :
      (mixedInverse p e τ j x F t).snd k = 0 := by
    rw [mixedInverse,linearMixed_slow p e τ j x ht hc,ite_eq_right hk]
    exact response_zero ht (edge_mem hl _) hu _
  refine ⟨⟨P_eq_iff.mpr fun k hk => ?_,P_eq_iff.mpr fun k hk =>
    hz k (by rintro rfl; contradiction) (fun r hr => P_eq_iff.mp (hf r hr).1.2 _ hk)⟩,
    hz 0 hj.ne (fun r hr => (hf r hr).2)⟩
  rw [mixedInverse,linearMixed_fast p e τ j x ht hc]
  exact response_zero ht (edge_mem hl _) (fun r hr => P_eq_iff.mp (hf r hr).1.1 _ hk) _


end FoldManifolds

