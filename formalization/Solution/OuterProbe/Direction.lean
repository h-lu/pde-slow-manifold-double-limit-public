module
public import Solution.OuterProbe.Raise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A concrete outward vector with bounded weak norm and positive pairing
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

theorem dual_pair (hh : 0 ≤ p.h) (hw : lower p (-p.h) v = w-P m w) :
    P m v = 0 ∧ ‖w-P m w‖^2 ≤ inner ℝ w v := by
  have hi : -p.h ≤ p.h := by linarith
  have hp : P m v = 0 := by
    apply lower_injective hi
    rw [lower_P p hi,hw,P_sub,P_idem,sub_self,lower_zero p hi]
  have hg : inner ℝ (P m w) v = 0 := by
    rw [← show inner ℝ w (P m v) = inner ℝ (P m w) v from by
      apply HasSum.unique (coord_inner _ _)
      exact (coord_inner _ _).congr_fun fun j => by by_cases hj : keeps m j <;> simp [P_apply,hj],
      hp,inner_zero_right]
  have ha := weak_inner_lower hh v
  rw [hw,inner_sub_left,hg,sub_zero] at ha
  exact ⟨hp,ha⟩

theorem outward_exists (hh : 0 ≤ p.h) (hr : 0 < R) (hc : low p e c = c)
    (hw : ‖c‖ = R) (ha : ‖P m (ext c)‖ ≤ R/2) :
    ∃ v : W, Outward p e R m c v ∧ ‖v‖ ≤ (q p (J p e))^p.h*R := by
  have hk : P (J p e) (ext c-P m (ext c)) = ext c-P m (ext c) := by
    have he : P (J p e) (ext c) = ext c := by unfold low at hc; rw [← ext_clip,hc]
    have h₀ : P (J p e) (P m (ext c)) = P m (P (J p e) (ext c)) :=
      eq_of_coords fun j => by
        by_cases hj : keeps m j <;> by_cases hj' : keeps (J p e) j <;> simp [P_apply,hj,hj']
    rw [P_sub,h₀,he]
  have ht : ext (c-clip m c) = ext c - P m (ext c) := by
    rw [show ext (c-clip m c) = ext c - ext (clip m c) from extLI.map_sub _ _,ext_clip]
  have h₁ : clip (J p e) (c-clip m c) = c-clip m c := by
    apply extLI.injective
    change ext _ = ext _
    rw [ext_clip,ht,hk]
  obtain ⟨v,hv,hz,hn⟩ := restore_finite hh (J_pos p e) h₁
  rw [ht] at hz
  obtain ⟨h₂,h₃⟩ := dual_pair hh hz
  have hb : ‖ext c - P m (ext c)‖ ≤ R := (prefix_tail_le m _).trans_eq ((norm_ext _).trans hw)
  have hl : R^2/2 ≤ ‖ext c‖^2 - ‖P m (ext c)‖^2 := by
    rw [norm_ext,hw]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2]
  refine ⟨v,⟨hv,h₂,by rwa [hz],by rwa [hz,prefix_inner],?_⟩,?_⟩
  · have hi : inner ℝ (ext c) (ext v) = inner ℝ c v := extLI.inner_map_map c v
    rw [prefix_square,hi] at h₃
    exact (show 0 < R^2/2 by positivity).trans_le (hl.trans h₃)
  · rw [← norm_ext (c-clip m c),ht] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (q_pos _ _).le _))

end FoldManifolds
