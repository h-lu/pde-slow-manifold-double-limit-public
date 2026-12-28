module
public import Solution.HeatRows.Sums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform and integral norms with a small zeroth order term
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

variable {φ : ℝ → ℝ}

/-- The sum of the two prescribed boundary norms. -/
def edgeNorm (S : ℕ → Prop) (l u : ℝ) (x : ℝ → X) :=
  ‖selectRows S (x u)‖ + ‖selectRows (fun j => ¬S j) (x l)‖

theorem edgeNorm_nn (S : ℕ → Prop) (l u : ℝ) (x : ℝ → X) : 0 ≤ edgeNorm S l u x :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem edgeNorm_forward (l u : ℝ) (x : ℝ → X) : edgeNorm (fun _ => False) l u x = ‖x l‖ := by
  have hi : selectRows (fun _ => False) (x u) = 0 :=
    eq_of_coords fun k => by simp [selectRows_apply]
  have hj : selectRows (fun _ => ¬ False) (x l) = x l :=
    eq_of_coords fun k => by simp [selectRows_apply]
  rw [edgeNorm,hi,hj,norm_zero,zero_add]

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem absorb_rows (hS : MixedEdges ν S) (ha : 0 ≤ a) (hc : a*(u-l) ≤ 1/4)
    (hφ : Area l u B φ) (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ a*‖x r‖ + φ r) :
    ∀ t ∈ Icc l u, ‖x t‖ ≤ 2*edgeNorm S l u x+4*B := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.order) h.cont.norm
  have hi := (Area.constant (mul_nonneg ha (norm_nonneg (x s))) l u).add hφ h.order
  have hg : Area l u ((u-l)*(a*‖x s‖)+B) (fun r => ‖f r‖) := by
    refine hi.majorize h.order h.load.norm fun r hr => ⟨norm_nonneg _,(hf _ hr).trans ?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hm hr) ha) _
  intro t ht
  refine (show ‖x t‖ ≤ ‖x s‖ from hm ht).trans ?_
  have hh := h.mixed_norm hS hs hg
  unfold edgeNorm
  linarith only [hh,mul_le_mul_of_nonneg_right hc (norm_nonneg (x s))]

theorem absorb_zero (hS : MixedEdges ν S) (ha : 0 ≤ a) (hc : a*(u-l) ≤ 1/4)
    (hφ : Area l u B φ) (hf : ∀ r ∈ Icc l u, ‖f r‖ ≤ a*(‖x r‖ + φ r))
    (he : edgeNorm S l u x = 0) :
    (∀ t ∈ Icc l u, ‖x t‖ ≤ 4*(a*B)) ∧ Area l u B (fun t => ‖x t‖) := by
  have ht (t) (hs : t ∈ Icc l u) : ‖x t‖ ≤ 4*(a*B) := by
    simpa only [he,mul_zero,zero_add] using h.absorb_rows hS ha hc (hφ.mul ha)
      (fun r hr => by simpa only [mul_add] using hf _ hr) t hs
  have hB := hφ.nonneg h.order
  refine ⟨ht,((Area.constant (show 0 ≤ 4*(a*B) by positivity) l u).mono ?_).majorize h.order
    h.cont.norm fun t hs => ⟨norm_nonneg _,ht t hs⟩⟩
  linarith only [mul_le_mul_of_nonneg_right hc hB]

end Diffusion

end FoldManifolds

