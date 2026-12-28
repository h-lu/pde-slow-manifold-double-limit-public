module
public import Solution.Transport.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consistency of every prefix under a change of observation time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e t l u : ℝ} {m : Frame} {x y : D} {Y Y' F : Path}

theorem Evolution.congr_path (h : Evolution p n e l u Y F) (hy : EqOn Y Y' (Icc l u)) :
    Evolution p n e l u Y' F := by
  refine ⟨h.1,h.2.1.congr hy.symm,h.2.2.1,fun t ht => ?_,fun j => ⟨?_,?_⟩⟩
  · rw [← hy ht]; exact h.2.2.2.1 t ht
  · intro s hs
    simpa only [← hy hs,← hy (left_mem_Icc.mpr h.1)] using (h.2.2.2.2 j).1 s hs
  · intro s hs
    simpa only [← hy hs,← hy (left_mem_Icc.mpr h.1)] using (h.2.2.2.2 j).2 s hs

theorem Extended.congr_path (h : Extended p n e l u Y) (hy : EqOn Y Y' (Icc l u)) :
    Extended p n e l u Y' := by
  obtain ⟨F,hF,hr⟩ := h
  exact ⟨F,hF.congr_path hy,fun _ ht => by rw [← hy ht]; exact hr _ ht⟩

theorem Mild.congr_path (h : Mild p n e l u Y) (hy : EqOn Y Y' (Icc l u)) :
    Mild p n e l u Y' := by
  obtain ⟨F,hF,hr⟩ := h
  exact ⟨F,hF.congr_path hy,fun _ ht => by rw [← hy ht]; exact hr _ ht⟩

theorem Prescription.reobserve (h : Prescription p n e m x) (h' : Prescription p n e m y)
    (hl : low p e y.snd = low p e x.snd)
    (hd : ∀ j, J p e ≤ j → keeps n j → high p e y.snd j = (m.inc x j y.fst).snd j)
    (j : ℕ) :
    EqOn (prefixPath p e m x j) (prefixPath p e m y j) (stepInterval p e) := by
  change EqOn (partialPath _ _ _) (partialPath _ _ _) _
  induction j with
  | zero => rw [partialPath_zero,partialPath_zero,hl]; exact fun _ _ => rfl
  | succ j ih =>
    rw [partialPath_succ,partialPath_succ]
    have hx := h.increments j
    have hy := h'.increments j
    by_cases hj : J p e ≤ j ∧ keeps n j
    · rw [ite_eq_left hj] at hx hy
      have he := (hx.1.observe y.fst).change_path ih
      rw [← hd j hj.1 hj.2] at he
      intro s hs
      exact congrArg₂ (· + ·) (ih hs) (hy.2.1 _ he hs)
    · rw [ite_eq_right hj] at hx hy
      rwa [hx,hy,add_zero,add_zero]

theorem Prescription.forward_value (h : Prescription p n e m x)
    (h' : Prescription p n e m y) (ht : y.fst ∈ Icc x.fst (last p e))
    (hl : low p e y.snd = low p e x.snd)
    (hd : ∀ j, J p e ≤ j → keeps n j → high p e y.snd j = (m.inc x j y.fst).snd j)
    (hc : TendstoUniformlyOn (prefixPath p e m x) Y atTop (Icc x.fst (last p e)))
    (hy : y.fst ∈ stepInterval p e) :
    Y y.fst = m.ψ y - meanPath p e y.fst := by
  have hu := hc.tendsto_at ht
  rw [h'.sum]
  exact tendsto_nhds_unique (hu.congr (fun j => h.reobserve h' hl hd j hy))
    (partialPath_tendsto h'.centered.summable _)


end FoldManifolds
