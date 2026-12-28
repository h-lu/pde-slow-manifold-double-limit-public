module
public import Solution.Frequency.Sequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subexponential control of Taylor and velocity estimates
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

theorem Subexp.congr (h : Subexp f₁ ν X₁) (he : ∀ x, X₁ x = X₂ x) : Subexp f₁ ν X₂ :=
  (funext he : X₁ = X₂) ▸ h

namespace HighSequence
variable (h : HighSequence f₁ ε₁ ν)
include h

theorem scalar (c : ℝ) : Subexp f₁ ν (fun _ => c) := Subexp.const h.large c

theorem number : Subexp f₁ ν (fun x => (ν x:ℝ)) := Subexp.freq h.large

theorem mu (p : Data) : Subexp f₁ ν (fun x => μ p (ν x)) :=
  ((h.number.pow 2).mul (h.scalar (μ p 1))).congr (fun x => (μ_eq_mul_sq p (ν x)).symm)

theorem successor (p : Data) : Subexp f₁ ν (fun x => μ p (ν x+1)) :=
  ((((h.number.add (h.scalar 1) h.large).pow 2)).mul (h.scalar (μ p 1))).congr
    (fun x => by rw [μ_eq_mul_sq p (ν x+1),Nat.cast_add_one])

theorem exponent (p : Data) (s : ℝ) : Subexp f₁ ν (fun x => q p (ν x) ^ s) := by
  apply (((h.scalar 1).add (h.mu p) h.large).pow ⌈s⌉₊).mono
  refine Eventually.of_forall fun x => ?_
  rw [abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_q p (ν x)) (Nat.le_ceil s)).trans_eq
    (Real.rpow_natCast _ _)

theorem inverse_floor (p : Data) (L B : ℝ) :
    Subexp f₁ ν (fun x => (testFloor p L B (ν x))⁻¹) := by
  refine ((((h.exponent p (p.h/2)).pow 2).mul (h.scalar 2)).mul
    ((h.number.pow 4).mul (h.scalar (2*L*B)))).congr fun x => ?_
  rw [testFloor,waveWeight,neg_div,Real.rpow_neg (q_pos _ _).le,spacing,
    mul_inv,inv_div,inv_div]
  simp only [div_eq_mul_inv,inv_pow,inv_inv]
  ring

variable (g : ForceJets p l K b C M)
include g

theorem length : Subexp f₁ ν (fun x => stepLength p (ε₁ x)) := by
  apply (((h.scalar (3*p.b)).mul h.reciprocal).add (h.scalar 1) h.large).mono
  filter_upwards [h.rate] with x he
  have hp := past_bounds p g.order (ε₁ x)
  dsimp only [stepLength,last]
  rw [abs_of_pos (sub_pos.mpr (hp.2.trans_le (div_nonneg (by linarith [g.entry]) he.1.le))),
    div_eq_mul_inv]
  linarith [hp.1]

theorem flow : Subexp f₁ ν (fun x => flowCost p l b C (ε₁ x)) := by
  apply ((h.scalar (Real.exp (forceLip p l b C))).mul
    (h.exponential (forceLip p l b C*(3*p.b)))).mono
  refine Eventually.of_forall fun x => ?_
  rw [flowCost,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp,stepLength,last,
    mul_sub,← mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (past_bounds p g.order (ε₁ x)).1 g.lip_nonneg]

theorem free : Subexp f₁ ν (fun x => freeCost p l b C (ε₁ x)) :=
  (h.flow g).mul (h.scalar _)

theorem change (N : ℝ) : Subexp f₁ ν (fun x => freeBend p l b C M N (ε₁ x)) :=
  (h.flow g).mul ((h.scalar (seedBend p N)).add ((h.length g).mul
    ((h.scalar _).mul ((h.free g).pow 2))) h.large)

theorem speed : Subexp f₁ ν (fun x => freeSpeedCost p l b C (ε₁ x)) :=
  (h.flow g).mul ((h.scalar _).add ((h.length g).mul (h.scalar _)) h.large)

theorem speed_change : Subexp f₁ ν (fun x => speedBend p l (ν x+1) b C M (ε₁ x)) :=
  (h.flow g).mul (((h.scalar _).add ((h.scalar _).add (h.successor p) h.large) h.large).add
    ((h.length g).mul (((h.scalar _).mul (h.free g)).mul
      ((h.scalar 1).add (h.speed g) h.large))) h.large)

theorem column (N H : ℝ) :
    Subexp f₁ ν (fun x => columnTaylor p l b C M N H (ε₁ x)) := by
  have hu := h.free g
  have hv := h.change g N
  have hh := h.scalar H
  have hc := (h.scalar 2).mul (((((hh.mul (hu.pow 2)).mul hu).add
    ((hh.mul hv).mul hu) h.large)).add ((hh.mul hu).mul hv) h.large)
  exact (h.flow g).mul ((h.scalar (seedError p N H)).add ((h.length g).mul hc) h.large)

end HighSequence

end FoldManifolds
