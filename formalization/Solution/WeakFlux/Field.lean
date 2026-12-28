module
public import Solution.WeakFlux.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential weights combined with Sobolev observation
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
variable {a₀ b₀ c₀ U₀ V₀ H₀ C₀ : ℝ} {X₀ X₁ Z W₀ W₁ Y Y₀ : ℝ → X}

def roll (p : Data) (i b l : ℝ) (x : ℝ → X) := lower p i ∘ weightedField (-b) l x

theorem roll_start (p : Data) (i b l : ℝ) (x : ℝ → X) :
    roll p i b l x l = lower p i (x l) := by simp [roll,weightedField]

theorem roll_coord (hi : i ≤ p.h) (b l : ℝ) (x : ℝ → X) (t : ℝ) (j : ℕ) :
    roll p i b l x t j = (q p j)^((i-p.h)/2) * (Real.exp (b*(t-l)) * x t j) := by
  simp only [roll,Function.comp_apply,lower_coord p hi,weightedField,fieldWeight,
    neg_neg,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

theorem roll_sub (hi : i ≤ p.h) (b l : ℝ) (x y : ℝ → X) (t : ℝ) :
    roll p i b l (x-y) t = roll p i b l x t - roll p i b l y t := by
  simp only [roll,Function.comp_apply,weightedField,Pi.sub_apply,smul_sub,lower_sub p hi]

theorem Diffusion.roll (h : Diffusion ν l u x f) (hi : i ≤ p.h) (b : ℝ) :
    Diffusion (fun j => ν j+-b) l u
      (FoldManifolds.roll p i b l x) (FoldManifolds.roll p i b l f) :=
  (h.weight (-b)).observe hi

theorem Diffusion.roll_free (h : Diffusion ν l u x 0) (hi : i ≤ p.h) (b : ℝ) :
    Diffusion (fun j => ν j+-b) l u (FoldManifolds.roll p i b l x) 0 := by
  have hz : FoldManifolds.roll p i b l 0 = 0 := by
    ext t j
    simp [roll_coord hi]
  simpa only [hz] using h.roll hi b

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem rolled_product (ha : 0 ≤ a) (hi : i ∈ Icc (-p.h) p.h) (b l : ℝ)
    (x : ℝ → X) (v : X) (t : ℝ) :
    ‖lower p i (fieldWeight (-b) l t • slowProduct p n a v (x t))‖ ≤
      a*productScale p*‖v‖*‖roll p i b l x t‖ := by
  rw [← slowProduct_scale hh hL]
  exact slowProduct_lower hh hL ha hi _ _

theorem rolled_linear (ha : 0 ≤ a) (hi : i ∈ Icc (-p.h) p.h) (b l : ℝ)
    (hv : ‖v‖ ≤ C) (he : f t = slowProduct p n a v (x t)) :
    ‖roll p i b l f t‖ ≤ a*productScale p*C*‖roll p i b l x t‖ := by
  have hp := productScale_nonneg p
  rw [roll,Function.comp_apply,weightedField,he]
  exact (rolled_product hh hL ha hi b l x v t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (mul_nonneg ha hp)) (norm_nonneg _))

end FoldManifolds

