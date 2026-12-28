module
public import Solution.Relaxation.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplication below the dual entrance order by a smoother factor
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

/-- All finite truncations of a multiplier are bounded one order higher. -/
def ExtraOrder (p : Data) (D₀ : ℝ) (x : X) :=
  ∀ S : Finset ℕ, ‖weighted p (p.h+1) S (coeff p x)‖ ≤ D₀

def extraData (p : Data) := {p with h := p.h+1}

theorem weighted_coeff (p : Data) (S : Finset ℕ) (x : X) (hj : j ∈ S) :
    coeff (extraData p) (weighted p (p.h+1) S (coeff p x)) j = coeff p x j := by
  change q p j ^ (-(p.h+1)/2) * _ = _
  rw [weighted_apply,ite_eq_left hj,← mul_assoc,← Real.rpow_add (q_pos p j),
    show -(p.h+1)/2+(p.h+1)/2 = 0 by ring,Real.rpow_zero,one_mul]

theorem weighted_lower (p : Data) (S : Finset ℕ) (x : X) (hs : s ≤ p.h) :
    ‖lower (extraData p) s (weighted p (p.h+1) S (coeff p x))‖ ≤ ‖lower p s x‖ := by
  have hs' : s ≤ (extraData p).h := hs.trans (le_add_of_nonneg_right zero_le_one)
  apply norm_le_of_coords
  intro j
  by_cases hj : j ∈ S
  · rw [lower_apply _ hs',weighted_coeff _ _ _ hj,lower_apply _ hs]
    exact le_rfl
  rw [lower_coord _ hs',weighted_apply,ite_eq_right hj,mul_zero,abs_zero]
  exact abs_nonneg _

theorem ExtraOrder.bilinear (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hs : s ∈ Icc (-(p.h+1)) p.h) (hx : ExtraOrder p D₀ x)
    (y z : X) (S T U : Finset ℕ) :
    (∑ l ∈ U, (q p l)^(s/2) * (∑ j ∈ S, coeff p x j *
      ∑ k ∈ T, coeff p y k * triple p j k l) * z l) ≤
      productScale (extraData p) * D₀ * ‖lower p s y‖ * ‖z‖ := by
  let a := extraData p
  have hi : s ∈ Icc (-a.h) a.h := ⟨hs.1,hs.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have h₁ : 1/2 < a.h := hh.trans_le (le_add_of_nonneg_right zero_le_one)
  have h₂ := product_sum_le a h₁ hL hi (weighted p (p.h+1) S (coeff p x))
    (weighted p (p.h+1) T (coeff p y)) z S T U
  have h₃ := productScale_nonneg a
  refine le_trans (le_of_eq ?_) (h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (hx S) h₃) (weighted_lower p T y hs.2)
      (norm_nonneg _) (mul_nonneg h₃ ((norm_nonneg _).trans (hx S)))) (norm_nonneg _)))
  refine Finset.sum_congr rfl fun l _ => congrArg (· * z l) (congrArg ((q p l)^(s/2) * ·)
    (Finset.sum_congr rfl fun j hj => ?_))
  rw [weighted_coeff p S x hj]
  refine congrArg (coeff p x j * ·) (Finset.sum_congr rfl fun k hk => ?_)
  rw [weighted_coeff p T y hk]
  rfl

theorem ExtraOrder.multiplier (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hs : s ∈ Icc (-(p.h+1)) p.h) (hx : ExtraOrder p D₀ x) (y : X) :
    ‖lower p s (mulX p x y)‖ ≤ productScale (extraData p)*D₀*‖lower p s y‖ := by
  have hS := productScale_nonneg (extraData p)
  have hD := (norm_nonneg _).trans (hx ∅)
  have hv : ∀ r : Finset ℕ, ∀ z : X, (∑ l ∈ r, lower p s (mulX p x y) l * z l) ≤
      productScale (extraData p)*D₀*‖lower p s y‖*‖z‖ := by
    intro r z
    simp only [lower_coord p hs.2,mulX_apply p hh hL,← mul_assoc,← Real.rpow_add (q_pos _ _),
      show (s-p.h)/2+p.h/2=s/2 by ring]
    refine le_of_tendsto (tendsto_finsetSum r fun l _ =>
      (((hasSum_product_outer p hh hL x y l).tendsto_sum_nat.const_mul
        ((q p l)^(s/2))).mul_const (z l))) (Eventually.of_forall fun n => ?_)
    refine le_of_tendsto (tendsto_finsetSum r fun l _ =>
      (((tendsto_finsetSum (Finset.range n) fun j _ =>
        ((hasSum_product_inner p hh hL y j l).tendsto_sum_nat.const_mul
          (coeff p x j))).const_mul ((q p l)^(s/2))).mul_const (z l)))
      (Eventually.of_forall fun m => ?_)
    exact hx.bilinear hh hL hs y z (Finset.range n) (Finset.range m) r
  obtain ⟨hm,hb⟩ := pack_of_dual_bound (by positivity) hv
  exact le_trans (le_of_eq (congrArg norm (eq_of_coords (fun j => (pack_apply hm j).symm)))) hb


end FoldManifolds
