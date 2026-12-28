module
public import Solution.Starter.Bounds
public import Solution.Selection.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of every mixed increment and of the observations under extension
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {D₀ R E₀ C₀ : ℝ}

theorem extendStart.prefix (p : Data) (e : ℝ) (f : Frame) (x : D) (j : ℕ) :
    EqOn (prefixPath p e f x j) (prefixPath p e (extendStart p e f) x j) (stepInterval p e) := by
  intro r hr
  simp only [prefixPath,extendStart,Pi.add_apply,reflected_same hr]

theorem Prescription.extend_start {x : D} (hf : Prescription p n e f x)
    (ht : x.fst ∈ stepInterval p e) : Prescription p n e (extendStart p e f) x := by
  obtain ⟨hh,h₁,h₂,H,h₃,h₄,h₅⟩ := hf
  refine ⟨fun j => ?_,h₁,?_,H,h₃,h₄,h₅.congr (Eventually.of_forall fun j =>
    (extendStart.prefix p e f x j).mono (Icc_subset_Icc_left ht.1))⟩
  · have hy := hh j
    by_cases hj : J p e ≤ j ∧ keeps n j
    · rw [ite_eq_left hj] at hy ⊢
      have hp := extendStart.prefix p e f x j
      exact ⟨hy.1.change_path hp,fun Y hY => hy.2.1 Y (hY.change_path hp.symm),hy.2.2⟩
    rw [ite_eq_right hj] at hy ⊢
    exact hy
  · simpa only [extendStart,reflected_same ht] using h₂

theorem BuiltChart.extend (hf : BuiltChart p n e E₀ M k A f)
    (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e) :
    BuiltChart p n e E₀ M k A (extendStart p e f) ∧ RegularStart p n e A k (extendStart p e f) := by
  refine ⟨⟨hf.steps,⟨hf.construction.1.extend,fun x hx =>
    (hf.construction.2 x hx).extend_start (observation_mem hh hb he hx.1)⟩,hf.transport,?_⟩,
      f,hf.construction.1,rfl⟩
  intro x hx j hj i hi
  have ht := observation_mem hh hb he hx.1
  simpa only [remainder,base,par_fst,prefixPath,extendStart,Pi.add_apply,reflected_same ht]
    using hf.remainder_est x hx j hj i hi


end FoldManifolds

