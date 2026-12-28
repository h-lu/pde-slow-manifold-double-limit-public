module
public import Solution.Height.Elliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Height of the homogeneous zero set and one-sided reaction bounds
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

namespace PreparedModel
variable (q : PreparedModel p)

theorem flat_bounds (ha : |a| < q.block.A) :
    q.block.B pde (par a 0) ∈ Icc 0 (q.branch.C/2*a^2) := by
  have hi := q.branch.displacement_bounds pde
    (show ‖(0:W)‖ < q.branch.Z₀ by simpa using q.branch.room.1) ha
  rw [FoldPlan.level_zero,FoldPlan.af_zero,sub_zero,sub_zero] at hi
  exact ⟨(mul_nonneg (half_pos q.branch.cpos).le (sq_nonneg a)).trans hi.1,hi.2⟩

theorem scalar_sign : ∃ c > 0,
    (∀ a, |a| < q.block.A → ∀ v, |v| ≤ p.b → v ≤ 0 → c*(-v) ≤ p.R.f (a,v,0)) ∧
    (∀ v ∈ Icc 0 p.b, p.R.f (0,v,0) ≤ c*(-v)) := by
  obtain ⟨c,hc,δ,hδ,hh⟩ := q.branch.signed
  have hz : ‖(0:W)‖ < δ := by simpa using hδ.1
  refine ⟨c,hc,fun a ha v hv hl => ?_,fun v hv => ?_⟩
  · have hv' := hv.trans q.block.vertical.le
    have h₀ := (q.flat_bounds ha).1
    have hi := (hh pde a ha _ hz v hv').1 (hl.trans h₀)
    rw [q.block.velocity_flat _ ha.le hv'] at hi
    exact (mul_le_mul_of_nonneg_left (by linarith only [h₀]) hc.le).trans hi
  · have ha : |(0:ℝ)| < q.block.A := by simpa using q.block.apos
    have hv' : |v| ≤ q.block.V := by
      rw [abs_of_nonneg hv.1]; exact hv.2.trans q.block.vertical.le
    have hi := (hh pde 0 ha _ hz v hv').2
    rw [q.block.velocity_flat _ ha.le hv',q.branch.base,zero_sub] at hi
    exact hi hv.1

theorem flat_force : ∃ D > 0, ∀ a, |a| < q.block.A →
    p.R.f (a,0,0) ≤ D*a^2 := by
  obtain ⟨_,_,D,hD,δ,hδ,hh⟩ := q.branch.residual
  refine ⟨D*(q.branch.C/2),mul_pos hD (half_pos q.branch.pos),fun a ha => ?_⟩
  have hi := q.flat_bounds ha
  have hv : |(0:ℝ)| ≤ q.block.V := by simpa using q.block.vpos.le
  have hf := (hh pde a ha 0 (by simpa using hδ.1) 0 hv hi.1).2
  rw [q.block.velocity_flat _ ha.le hv,sub_zero] at hf
  rw [mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_left hi.2 hD.le)

end PreparedModel

end FoldManifolds

