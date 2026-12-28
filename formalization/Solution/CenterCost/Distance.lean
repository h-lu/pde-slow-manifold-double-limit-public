module
public import Solution.CenterCost.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the squared observation penalty on admissible lines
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
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

def penaltySlope (p : Data) (n m : ℕ) (e a : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical)
    (m₀ : Frame) (c c₀ v : W) :=
  2 * inner ℝ (recalled p n m e m₀ c - ext c₀)
    (pullHeat p e m (m₀.τ c) (quadSlow p n e φ κ₀ c v (m₀.τ c) +
      rowSlope n m₀ c v • lastLoad p n e a φ κ₀ m₀ c))

theorem left_improves (hf : HasDerivAt φ d 0) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), φ s < φ 0 := by
  filter_upwards [hf.tendsto_slope_zero_left.eventually (lt_mem_nhds hd),self_mem_nhdsWithin]
    with s hs hs'
  rw [zero_add,smul_eq_mul] at hs
  by_contra! hh
  exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (inv_nonpos.mpr (show s < 0 from hs').le) (sub_nonneg.mpr hh))

theorem toward_center (hv : 0 < inner ℝ c v₀) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), ‖centerLine c v₀ s‖ < ‖c‖ := by
  have hd := (centerLine_deriv c v₀).norm_sq
  rw [centerLine_zero] at hd
  filter_upwards [left_improves hd (mul_pos (by norm_num) hv)] with t ht
  rw [centerLine_zero] at ht
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ht

namespace CenterMin
variable (g : CenterMin p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀)
include g

theorem cost_deriv (hv : low p e v₀ = v₀) :
    HasDerivAt (centerCost p n m e m₀ c₀ ∘ centerLine c v₀)
      (e^2*rowSlope n m₀ c v₀ + penaltySlope p n m e a φ κ₀ m₀ c c₀ v₀) 0 := by
  have hd := ((g.rate g.site v₀).const_mul (e^2)).add
    (((g.recalled_diff g.site hv).sub_const (ext c₀)).norm_sq)
  simp only [Function.comp_apply,centerLine_zero] at hd
  exact hd

theorem outward (hv : low p e v₀ = v₀) (hp : 0 < inner ℝ c v₀) :
    e^2*rowSlope n m₀ c v₀ + penaltySlope p n m e a φ κ₀ m₀ c c₀ v₀ ≤ 0 := by
  by_contra! hh
  obtain ⟨s,hs,ht⟩ := ((left_improves (g.cost_deriv hv) hh).and (toward_center hp)).exists
  rw [Function.comp_apply,Function.comp_apply,centerLine_zero] at hs
  exact hs.not_ge (g.best (show centerLine c v₀ s ∈ coreBall p e R from
    ⟨centerLine_low g.site.1 hv s,ht.le.trans g.site.2⟩))

theorem critical (hi : ‖c‖ < R) (hv : low p e v₀ = v₀) :
    e^2*rowSlope n m₀ c v₀ + penaltySlope p n m e a φ κ₀ m₀ c c₀ v₀ = 0 := by
  refine IsLocalMin.hasDerivAt_eq_zero ?_ (g.cost_deriv hv)
  filter_upwards [centerLine_eventually hi v₀] with s hs
  rw [Function.comp_apply,Function.comp_apply,centerLine_zero]
  exact g.best (show centerLine c v₀ s ∈ coreBall p e R from
    ⟨centerLine_low g.site.1 hv s,hs.le⟩)

end CenterMin

end FoldManifolds

