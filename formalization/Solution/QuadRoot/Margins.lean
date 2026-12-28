module
public import Solution.FastGain.End
public import Solution.Elliptic.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consequences of the fixed section margins for the quadratic fast field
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
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}

def entryGap (p : Data) := -2*ub p

structure QuadCase (p : Data) : Prop where
  hh : 1/2 < p.h
  hπ : p.L = Real.pi
  model : p.R.f = (quadratic 2).f
  sections : Sections p
  margins : ∃ K ≥ 1, SectionMargins p K

namespace QuadCase
variable (h : QuadCase p)
include h

theorem length : 0 < p.L := h.hπ.symm ▸ Real.pi_pos

theorem root : entryGap p = 2*Real.sqrt (p.b+2*p.b^2) := by
  have ht := h.sections.base.2
  rw [h.model] at ht
  change (ub p)^2-p.b-2*p.b^2 = 0 at ht
  rw [← show (ub p)^2 = p.b+2*p.b^2 from by linarith,Real.sqrt_sq_eq_abs,
    abs_of_neg h.sections.negative,entryGap]
  ring

theorem first : pb p = -entryGap p := by
  rw [pb,h.model]
  have hd := ((((hasDerivAt_id' (ub p)).pow 2).sub_const p.b).sub_const (2*p.b^2)).deriv
  change deriv (fun x : ℝ => x^2-p.b-2*p.b^2) (ub p) = _
  refine hd.trans ?_
  unfold entryGap
  norm_num

theorem second : qb p = -(1+4*p.b) := by
  rw [qb,h.model]
  have hd := (((hasDerivAt_id' p.b).const_sub (ub p^2)).sub
    (((hasDerivAt_id' p.b).pow 2).const_mul (2:ℝ))).deriv
  change deriv (fun x : ℝ => ub p^2-x-2*x^2) p.b = _
  refine hd.trans ?_
  norm_num
  ring

theorem pos : 0 < entryGap p := mul_pos_of_neg_of_neg (by norm_num) h.sections.negative

theorem tiny : entryGap p < 1/5000000 := by
  obtain ⟨K,_,hm⟩ := h.margins
  have hh := hm.2.1
  rw [← h.root,A₀] at hh
  norm_num at hh
  linarith only [hh]

theorem height : max |ub p| p.ρ < 1/20000 := by
  obtain ⟨K,hK,hm⟩ := h.margins
  have hh := hm.2.2.1
  rw [← h.root,A₀,entryGap,show -2*ub p/2 = |ub p| by rw [abs_of_neg h.sections.negative]; ring] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hK ((abs_nonneg _).trans
    (le_max_left |ub p| p.ρ))]

theorem small : 1+4*p.b < 2 := by
  obtain ⟨_,_,hm⟩ := h.margins
  exact hm.2.2.2

end QuadCase

end FoldManifolds
