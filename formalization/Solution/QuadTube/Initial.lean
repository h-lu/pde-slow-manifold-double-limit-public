module
public import Solution.QuadTube.Stay
public import Solution.Passage.Left
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An entrance margin at the negative starting time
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

theorem QuadStep.past_close (h : QuadStep p e R A)
    (hφ : Homogeneous p e C (past p e) T φ)
    (hi : ∀ t ∈ Icc (past p e) T, |φ t| ≤ p.d) :
    |φ (past p e) - φ 0| ≤ (p.d^2+2)*(-past p e) := by
  have hp := (past_bounds p h.hh e).2.le
  have ht := hφ.2.2.2.2.1
  have hd (t) (hh : t ∈ Icc (past p e) 0) := (hφ.2.2.2.2.2.2 t
    (Icc_subset_Icc_right ht.le hh)).1
  have hv := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hs => (hd _ hs).hasDerivWithinAt) (C := p.d^2+2) (fun t hs => by
      have hm := sq_le_sq.mpr ((hi t (Icc_subset_Icc_right ht.le hs)).trans (le_abs_self _))
      have hl : 0 ≤ last p e := div_nonneg (by linarith [h.sections.1]) h.he.1.le
      have hw := abs_le.mp (clock_le p h.hh h.he (Icc_subset_Icc_right hl hs))
      rw [Real.norm_eq_abs,h.model]
      change |φ t^2-clock p e t-2*(clock p e t)^2| ≤ _
      rw [abs_le]
      constructor <;> nlinarith [hw.1,hw.2,h.toQuadCase.depth,sq_nonneg (φ t),sq_nonneg p.d])
    (right_mem_Icc.mpr hp) (left_mem_Icc.mpr hp)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonpos hp] at hv

theorem QuadSpace.initial_margin (h : QuadSpace p R A) (hB : 1 ≤ p.B) (C : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), QuadStep p e R A ∧ ∀ φ T,
      Homogeneous p e C (past p e) T φ → (∀ t ∈ Icc (past p e) T, |φ t| ≤ p.d) →
      |φ (past p e)| + 3*R - past p e < A := by
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), (p.d^2+3)*e^2 + C*e < R :=
    ((show Continuous (fun e : ℝ => (p.d^2+3)*e^2+C*e) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using h.posR))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h.step,hh] with e hs he
  refine ⟨hs,fun φ T hφ hi => ?_⟩
  have ht := hs.past_close hφ hi
  rw [hφ.2.2.1] at ht
  have hp := (past_short h.hh hB hs.he.1).1
  linarith only [he,ht,h.initial,mul_le_mul_of_nonneg_left hp
    (show 0 ≤ p.d^2+3 by positivity),hφ.2.1,abs_sub_abs_le_abs_sub (φ (past p e)) (ai p e),
    abs_sub_abs_le_abs_sub (ai p e) (ub p)]

end FoldManifolds

