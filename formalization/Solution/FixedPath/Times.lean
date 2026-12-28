module
public import Solution.FixedPath.Physical
public import Solution.Lower.Times
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arrival estimates uniform over positive levels and the zero level
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}

variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {B₀ R₀ : ℝ}

namespace FixedPaths
variable (h : FixedPaths j₀ B₀ R₀ S)
include h

theorem hit_gain (he : e ∈ Ioc 0 S.ε₀) (hw : ‖w‖ ≤ R₀/4)
    (hl : LocalPassage (chosen p B₀ R₀) n e c (S.m e n))
    (hg : EntryGraph (chosen p B₀ R₀) n e C k (S.m e n)) (hC : 0 < C)
    (ha : α ∈ Icc 0 p.ρ) (hD : ∀ Δ ∈ Ioc 0 D₀, CloseInputs z j₀.a j₀.r j₀.c j₀.H Δ)
    (hδ : (C+1)*‖w‖ ≤ D₀) :
    e*|flightTime n (S.m e n) w α-flightTime n (S.m e n) 0 α| ≤
      offsetGain z j₀.c j₀.H*(C+1)*‖w‖ := by
  by_cases hz : w = 0
  · simp [hz]
  have h₀ : ‖(0:W)‖ ≤ R₀/4 := by rw [norm_zero]; linarith [h.radius.1]
  obtain ⟨u,hu⟩ := h.launch he h₀ n
  obtain ⟨u',hu'⟩ := h.launch he hw n
  have hv := (h.physical he n).passage_time h₀ ha
  have hv' := (h.physical he n).passage_time hw ha
  have hΔ : (C+1)*‖w‖ ∈ Ioc 0 D₀ :=
    ⟨mul_pos (by linarith) (norm_pos_iff.mpr hz),hδ⟩
  have hi : FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e n n _ _ _ _ _ _ p.h ((C+1)*‖w‖) :=
    ⟨hu,hu',hu.toMovingFields,hu'.toMovingFields,.refl n,⟨by linarith [q.domain.order],le_rfl⟩,
      by
        rw [obs_self]
        exact (h.physical he n).launch_bound hl hg hC h.radius.1
          q.block.tests.sections.2.1 hw,Or.inl rfl⟩
  have hx := (hi.level j₀.stage (h.paths _ he n).small (hD _ hΔ) j₀.negative
    (Ioc_subset_Icc_self hv.1) (Ioc_subset_Icc_self hv'.1) (ha.1.trans_eq hv.2.symm)
    (hv.2.trans hv'.2.symm)).2
  rwa [abs_mul,abs_of_pos he.1,← mul_assoc] at hx

theorem hit_age (he : e ∈ Ioc 0 S.ε₀) (hw : ‖w‖ ≤ R₀/4)
    (ha : α ∈ Icc 0 p.ρ) (n : ℕ) : 4*j₀.a/e ≤ flightTime n (S.m e n) w α := by
  obtain ⟨_,hu⟩ := h.launch he hw n
  have hv := (h.physical he n).passage_time hw ha
  exact hu.hit_late j₀.negative (Ioc_subset_Icc_self hv.1) (ha.1.trans_eq hv.2.symm)

end FixedPaths


end FoldManifolds

