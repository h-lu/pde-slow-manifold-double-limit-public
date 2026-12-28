module
public import Solution.Tangent.Hits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restriction to prefixes and uniqueness through a first stop
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l s t u : ℝ} {Y H Z : Path}

theorem Heat.prefix {k : ℝ} {x f : ℝ → ℝ} (h : Heat k l u x f) (ht : t ≤ u) :
    Heat k l t x f := fun r hr => h r (Icc_subset_Icc_right ht hr)

theorem Evolution.prefix (h : Evolution p n e l u Y H) (ht : t ∈ Icc l u) :
    Evolution p n e l t Y H := by
  have hi : Icc l t ⊆ Icc l u := Icc_subset_Icc_right ht.2
  exact ⟨ht.1,h.2.1.mono hi,h.2.2.1.mono hi,fun _ hs => h.2.2.2.1 _ (hi hs),fun j =>
    ⟨(h.2.2.2.2 j).1.prefix ht.2,(h.2.2.2.2 j).2.prefix ht.2⟩⟩

theorem Mild.prefix (h : Mild p n e l u Y) (ht : t ∈ Icc l u) : Mild p n e l t Y := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨F,hF.prefix ht,fun _ hs => hf _ (Icc_subset_Icc_right ht.2 hs)⟩

theorem Mild.continuous (h : Mild p n e l u Y) : ContinuousOn Y (Icc l u) := by
  obtain ⟨_,hf,_⟩ := h
  exact hf.2.1

theorem Mild.retained (h : Mild p n e l u Y) (ht : t ∈ Icc l u) :
    FoldManifolds.retained n (Y t) := by
  obtain ⟨_,hf,_⟩ := h
  exact hf.2.2.2.1 _ ht

theorem Flow.prefix (h : Flow p n e l u Y) (ht : t ∈ Icc l u) : Flow p n e l t Y :=
  ⟨h.1.prefix ht,fun _ hs => h.2 _ (Icc_subset_Icc_right ht.2 hs)⟩

theorem Stop.le_of_start (h : Stop p n e l u Y) (h' : Stop p n e l t Z) (he : Y l = Z l) :
    u ≤ t := by
  by_contra! hlt
  have hz := h.1.2 t ⟨h'.2.1,hlt.le⟩ Z h'.1.1 he.symm
  have hzt := hz (right_mem_Icc.mpr h'.2.1)
  have hu := h.2.2.2 t ⟨h'.2.1,hlt⟩
  rw [Function.comp_apply,← hzt] at hu
  exact hu.ne h'.2.2.1

theorem Stop.unique (h : Stop p n e l u Y) (h' : Stop p n e l t Z) (he : Y l = Z l) :
    u = t ∧ EqOn Y Z (Icc l u) := by
  have hut := h.le_of_start h' he
  exact ⟨le_antisymm hut (h'.le_of_start h he.symm),h'.1.2 u ⟨h.2.1,hut⟩ Y h.1.1 he⟩

theorem Invariant.stays {V : Set E} (h : Invariant p n e V)
    (hs : Stop p n e 0 u Y) (h₀ : Y 0 ∈ V) : MapsTo Y (Icc 0 u) V := by
  obtain ⟨t,Z,he,hz,hz'⟩ := h _ h₀
  obtain ⟨rfl,ha⟩ := hs.unique hz he.symm
  intro r hr
  rw [ha hr]
  exact hz' hr


end FoldManifolds
