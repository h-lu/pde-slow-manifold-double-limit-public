module
public import Solution.HeatRows.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two projections with mixed boundary conditions and integrable forcing
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}

def MixedEdges (ν : ℕ → ℝ) (S : ℕ → Prop) : Prop :=
  (∀ j, S j → ν j ≤ 0) ∧ ∀ j, ¬S j → 0 ≤ ν j

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem row_bound (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u)
    (hd : ∀ k, S k → 0 ≤ ν k*(t-τ)) (hf : Area l u B (fun r => ‖f r‖)) :
    ‖selectRows S (x t)‖ ≤ ‖selectRows S (x τ)‖ + B := by
  rw [h.directed_integral hτ ht hd]
  exact (norm_add_le _ _).trans (add_le_add (directed_norm _ _ _ _)
    (hf.vector hτ ht fun _ _ => directed_norm _ _ _ _))

theorem mixed_norm (hS : MixedEdges ν S) (ht : t ∈ Icc l u)
    (hf : Area l u B (fun r => ‖f r‖)) :
    ‖x t‖ ≤ ‖selectRows S (x u)‖ + ‖selectRows (fun j => ¬S j) (x l)‖ + 2*B := by
  have h₀ := h.row_bound (S := S) (right_mem_Icc.mpr h.order) ht (fun j hj =>
    mul_nonneg_of_nonpos_of_nonpos (hS.1 _ hj) (sub_nonpos.mpr ht.2)) hf
  have h₁ := h.row_bound (S := fun j => ¬S j) (left_mem_Icc.mpr h.order) ht (fun j hj =>
    mul_nonneg (hS.2 _ hj) (sub_nonneg.mpr ht.1)) hf
  rw [← selectRows_add_compl S (x t)]
  exact (norm_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

theorem forward_norm (hν : ∀ k, 0 ≤ ν k) (ht : t ∈ Icc l u)
    (hf : Area l u B (fun r => ‖f r‖)) :
    ‖x t‖ ≤ ‖x l‖ + B := by
  rw [h.integral hν ht]
  have hi {s : ℝ} (hs : 0 ≤ s) (w : X) : ‖fieldHeat ν s w‖ ≤ ‖w‖ := by
    simpa using fieldHeat_decay le_rfl hν hs w
  refine (norm_add_le _ _).trans (add_le_add (hi (sub_nonneg.mpr ht.1) _)
    (hf.vector (left_mem_Icc.mpr h.order) ht ?_))
  rw [uIcc_of_le ht.1]
  exact fun r hr => hi (sub_nonneg.mpr hr.2) _

end Diffusion

end FoldManifolds

