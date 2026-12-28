module
public import Solution.OuterProbe.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a finite label from its weakly observed coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

def dualRaise (p : Data) (n : ℕ) (j : ℕ) := if j < n then (q p j)^p.h else 0

theorem dualRaise_le (hh : 0 ≤ p.h) (n j : ℕ) :
    |dualRaise p n j| ≤ (q p n)^p.h := by
  unfold dualRaise
  split
  · rename_i h
    rw [abs_of_pos (Real.rpow_pos_of_pos (q_pos p j) _)]
    exact Real.rpow_le_rpow (q_pos _ _).le (q_mono _ h.le) hh
  · rw [abs_zero]
    exact Real.rpow_nonneg (q_pos _ _).le _

theorem dualRaise_identity (hh : 0 ≤ p.h) (hn : 0 < n) (hw : P n w = w) :
    lower p (-p.h) (diagonal (dualRaise p n) w) = w := by
  apply eq_of_coords
  intro j
  rw [lower_coord p (by linarith : -p.h ≤ p.h),diagonal_apply (dualRaise_le hh _),
    dualRaise]
  split
  · rw [← mul_assoc,← Real.rpow_add (q_pos p _),
      show (-p.h-p.h)/2+p.h = 0 by ring,Real.rpow_zero,one_mul]
  · rename_i hj
    rw [coord_eq_zero_of_P hn hw (le_of_not_gt hj),mul_zero,mul_zero]

theorem weak_inner_lower (hh : 0 ≤ p.h) (w : X) :
    ‖lower p (-p.h) w‖^2 ≤ inner ℝ (lower p (-p.h) w) w := by
  apply hasSum_le _ (hasSum_sq _) (coord_inner _ _)
  intro j
  rw [lower_coord p (by linarith : -p.h ≤ p.h),mul_pow,mul_assoc,← sq]
  rw [sq ((q p j)^((-p.h-p.h)/2))]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (Real.rpow_nonneg (q_pos p j).le _) (weight_le_one p (by linarith : -p.h ≤ p.h) j))
    (sq_nonneg _)

theorem restore_finite (hh : 0 ≤ p.h) (hn : 0 < n) (hw : clip n c = c) :
    ∃ v : W, clip n v = v ∧ lower p (-p.h) (ext v) = ext c ∧ ‖v‖ ≤ (q p n)^p.h * ‖c‖ := by
  let y := diagonal (dualRaise p n) (ext c)
  have h₀ : P n (ext c) = ext c := by rw [← ext_clip,hw]
  have hy : lower p (-p.h) y = ext c := dualRaise_identity hh hn h₀
  have hi : ext (tail y) = y := by
    have hz : y 0 = 0 := by rw [← lower_mean (p := p) (by linarith : -p.h ≤ p.h),hy,ext_zero_apply]
    rw [ext_tail,Q,P_one,hz,flat_zero,sub_zero]
  refine ⟨tail y,?_,by rwa [hi],(norm_tail_le _).trans ?_⟩
  · apply extLI.injective
    change ext _ = ext _
    rw [ext_clip,hi]
    apply lower_injective (by linarith : -p.h ≤ p.h)
    rw [lower_P p (by linarith : -p.h ≤ p.h),hy,h₀]
  · exact (diagonal_norm_le (dualRaise_le hh _) (ext c)).trans_eq (by rw [norm_ext])

end FoldManifolds
