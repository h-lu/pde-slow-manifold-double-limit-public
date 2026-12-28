module
public import Solution.QuadSign.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heat decay outside a finite block and the low-mode leakage of a variation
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

theorem fieldHeat_off (hn : ∀ j, 0 ≤ ν j) (hν : ∀ j, m ≤ j → β ≤ ν j)
    (ht : 0 ≤ t) (hv : P m v = 0) :
    ‖fieldHeat ν t v‖ ≤ Real.exp (-β*t)*‖v‖ := by
  apply norm_le_of_coords_mul (Real.exp_pos _).le
  intro j
  rw [fieldHeat_apply hn ht,abs_mul,abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt m j with hj|hj
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hν j hj)) ht))
      (abs_nonneg _)
  · have ha : v j = 0 := by
      have ha : P m v j = 0 := by rw [hv]; rfl
      rwa [P_apply,ite_eq_left (show keeps m j from .inr hj)] at ha
    rw [ha,abs_zero,mul_zero,mul_zero]

theorem fieldHeat_head (hn : ∀ j, 0 ≤ ν j) (ht : 0 ≤ t) (hv : P m v = 0) :
    P m (fieldHeat ν t v) = 0 := by
  apply eq_of_coords
  intro j
  have hh : P m v j = 0 := by rw [hv]; rfl
  rw [P_apply] at hh
  rw [P_apply,fieldHeat_apply hn ht]
  split <;> rename_i h
  · rw [ite_eq_left h] at hh
    rw [hh,mul_zero]
    rfl
  · rfl

theorem QuadLaunch.high_leak (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c)
    (h₀ : clip n v₀ = v₀) (hi : i ∈ Icc (-p.h) p.h) (hv : P m (ext v₀) = 0)
    (ht : t ∈ Icc (past p e) u) :
    ‖P m (lower p i (quadSlow p n e φ κ₀ c v₀ t))‖ ≤
      2*(feedbackLip p a*(u-past p e))*‖lower p i (ext v₀)‖ := by
  have hg := (norm_P_le m _).trans (g.slow_approx h₀ hi ht)
  have hh : P m (lower p i (ext v₀)) = 0 := by rw [← lower_P p hi.2,hv,lower_zero p hi.2]
  rwa [P_sub,fieldHeat_head (slowRate_nonneg p g.slow.he.1.le) (sub_nonneg.mpr ht.1) hh,
    sub_zero] at hg

theorem QuadLaunch.high_damp (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c)
    (h₀ : clip n v₀ = v₀) (hi : i ∈ Icc (-p.h) p.h) (hv : P m (ext v₀) = 0)
    (hβ : 0 ≤ β) (hm : β ≤ e*μ p m)
    (hs : Real.exp (β*(u-past p e))*(2*(feedbackLip p a*(u-past p e))) ≤ 1)
    (ht : t ∈ Icc (past p e) u) :
    ‖roll p i β (past p e) (quadSlow p n e φ κ₀ c v₀) t‖ ≤ 2*‖lower p i (ext v₀)‖ := by
  have hh : P m (lower p i (ext v₀)) = 0 := by rw [← lower_P p hi.2,hv,lower_zero p hi.2]
  have hd := fieldHeat_off (slowRate_nonneg p g.slow.he.1.le)
    (fun j hj => hm.trans (mul_le_mul_of_nonneg_left (μ_mono p hj) g.slow.he.1.le))
    (sub_nonneg.mpr ht.1) hh
  have hp : Real.exp (β*(t-past p e))*(2*(feedbackLip p a*(u-past p e))) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 _) hβ)) (mul_nonneg (by norm_num)
        (mul_nonneg g.slow.lip (sub_nonneg.mpr g.stop.1)))).trans hs
  rw [roll_norm hi.2]
  refine (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans
    (add_le_add (g.slow_approx h₀ hi ht) hd)) (Real.exp_pos _).le).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc _ (Real.exp _),← Real.exp_add,
    show β*(t-past p e)+ -β*(t-past p e) = 0 by ring,Real.exp_zero,one_mul,two_mul ‖lower p i (ext v₀)‖]
  exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hp) _

end FoldManifolds
