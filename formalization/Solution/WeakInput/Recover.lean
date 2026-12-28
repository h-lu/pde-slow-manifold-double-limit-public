module
public import Solution.WeakInput.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Returning from order minus h to the full starting block
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}
variable {v₂ : W} {K₀ : ℝ} {k' : Critical}

def inputDepth (p : Data) := ⌈(2*p.h+2)/(deltaH p/2)⌉₊

def inputBlock (p : Data) := 2^(inputDepth p+1)

theorem inputDepth_power (hh : 1/2 < p.h) :
    blockPower p (-p.h) (inputDepth p) = -(2*p.h+2) := by
  have ht := (div_le_iff₀ (half_pos (deltaH_pos p hh))).mp
    (Nat.le_ceil ((2*p.h+2)/(deltaH p/2)))
  unfold blockPower inputDepth
  exact le_antisymm (max_le (by linarith) (by linarith only [ht])) ((le_of_eq (by ring)).trans
    (le_max_left _ _))

theorem inputBlock_pos (p : Data) : 0 < inputBlock p := by unfold inputBlock; positivity

theorem input_weight (hh : 1/2 < p.h) (e : ℝ) (v w : W) :
    ‖low p e v-low p e w‖ ≤ (q p (J p e))^p.h * labelDist p (-p.h) (J p e) v w := by
  have h₁ := q_pos p (J p e)
  let x := ext (low p e v - low p e w)
  have hp : P (J p e) x = x := by unfold x; rw [← ext_clip,clip_sub,low,clip_idem,clip_idem]
  rw [← norm_ext]
  change ‖x‖ ≤ _ * ‖lower p (-p.h) x‖
  apply norm_le_of_coords_mul (by positivity)
  intro j
  by_cases hj : j < J p e
  · have h₂ := q_pos p j
    rw [lower_coord _ (by linarith : -p.h ≤ p.h),abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos h₂ _),← mul_assoc,show (-p.h-p.h)/2 = -p.h by ring,
      Real.rpow_neg h₂.le,← div_eq_mul_inv]
    exact le_mul_of_one_le_left (abs_nonneg _)
      ((one_le_div (Real.rpow_pos_of_pos h₂ _)).mpr
        (Real.rpow_le_rpow h₂.le (q_mono p hj.le) (by linarith)))
  rw [coord_eq_zero_of_P (J_pos _ _) hp (le_of_not_gt hj),abs_zero]
  positivity

def labelPrice (p : Data) (l : ℕ) (b C e E₀ : ℝ) :=
  (q p (J p e))^p.h * inputPrice p l b C e E₀ ^ (inputDepth p+1) *
    (2*(inputBlock p:ℝ))^(2*p.h+2)

end FoldManifolds
