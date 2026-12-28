module
public import Solution.PacketPair.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite superposition without cross frequencies in the retained band
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}
variable {i₀ j₀ k₀ k₁ r₀ r₁ l₀ : ℕ} {X₀ X₁ X₂ : X} {a₀ b₀ c₀ a₁ b₁ : ℝ}

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem form_linear (j : ℕ) (v : X) :
    IsLinearMap ℝ (fun w : X => pulseForm p e a j w v) :=
  ⟨fun _ _ => h.form_add _ _ _ _,fun b w => by
    rw [pulseForm_comm,h.form_smul,pulseForm_comm,smul_eq_mul]⟩

theorem form_sum {ι : Type} (j : ℕ) (s : Finset ι) (u : ι → X) (v : X) :
    pulseForm p e a j (∑ k ∈ s, u k) v = ∑ k ∈ s, pulseForm p e a j (u k) v :=
  map_sum (h.form_linear j v).mk' u s

theorem form_diag {ι : Type} [Fintype ι] (j : ℕ) (u : ι → X)
    (h₀ : ∀ k k', k ≠ k' → pulseForm p e a j (u k) (u k') = 0) :
    pulseForm p e a j (∑ k, u k) (∑ k, u k) = ∑ k, pulseForm p e a j (u k) (u k) := by
  rw [h.form_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pulseForm_comm,h.form_sum,Finset.sum_eq_single k (fun i _ hi => h₀ _ _ hi)
    (fun h => False.elim (h (Finset.mem_univ _)))]

theorem form_scale (j : ℕ) (v w : X) (b c : ℝ) :
    pulseForm p e a j (b • v) (c • w) = b*c*pulseForm p e a j v w := by
  rw [h.form_smul,pulseForm_comm,h.form_smul,pulseForm_comm]
  ring

end SlowBox

end FoldManifolds

