module
public import Solution.QuadRoot.High
public import Solution.Damping.Barrier
public import Solution.Cone.Compare
public import Solution.HighColumns.Case
public import Solution.Threshold.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open margins for the fast orbit up to the first exit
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
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}

structure QuadSpace (p : Data) (R A : ℝ) : Prop extends QuadCase p where
  posR : 0 < R
  top : max |ub p| p.ρ < A
  smallA : A < 1/10000
  room : A+16*R < p.d
  initial : |ub p| + 4*R < A
  square : p.b+2*p.b^2+8*R^2 < A^2
  slope : 24*productScale p*R ≤ 1/2000
  loss : entryLoss p*R ≤ 1
  absorb : 12*productScale p*R ≤ entryGap p

namespace QuadCase
variable (h : QuadCase p)
include h

theorem depth : p.b < 1/100 := by
  have ht : 2*Real.sqrt (p.b+2*p.b^2) < 1/5000000 := h.root ▸ h.tiny
  nlinarith only [h.sections.1,ht,Real.sqrt_nonneg (p.b+2*p.b^2),
    Real.sq_sqrt (show 0 ≤ p.b+2*p.b^2 by have := h.sections.1; positivity),
    sq_nonneg p.b]

theorem choose_space :
    ∃ A, ∀ᶠ R in 𝓝[>] (0:ℝ), QuadSpace p R A := by
  have ht : max |ub p| p.ρ < min (1/10000) p.d :=
    lt_min (by linarith [h.height]) h.sections.2.2.1
  obtain ⟨A,ha,hb⟩ := exists_between ht
  have h₁ := (le_max_left _ _).trans_lt ha
  have h₂ : p.b + 2*p.b^2 < A^2 := by
    have hi := h.sections.base.2
    rw [h.model] at hi
    change ub p^2 - p.b - 2*p.b^2 = 0 at hi
    nlinarith only [hi,abs_nonneg (ub p),h₁,sq_abs (ub p)]
  have hs : ∀ᶠ R in 𝓝[>] (0:ℝ), p.b+2*p.b^2+8*R^2 < A^2 :=
    ((show Continuous (fun R : ℝ => p.b+2*p.b^2+8*R^2) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using h₂))).filter_mono nhdsWithin_le_nhds
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hb
  refine ⟨A,?_⟩
  filter_upwards [self_mem_nhdsWithin,tiny_mul 16 (sub_pos.mpr h₄),
    tiny_mul 4 (sub_pos.mpr h₁),hs,tiny_mul (24*productScale p) (by norm_num : (0:ℝ)<1/2000),
    tiny_mul (entryLoss p) one_pos,tiny_mul (12*productScale p) h.pos] with R hr h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨h,hr,ha,h₃,by linarith,by linarith,h₇,h₈.le,h₉.le,h₁₀.le⟩

end QuadCase

namespace QuadSpace
variable (h : QuadSpace p R A)
include h

theorem positive : 0 < A := h.sections.2.1.trans ((le_max_right _ _).trans_lt h.top)
theorem radius : R < 1/10000 := by linarith [h.initial,h.smallA,h.posR,abs_nonneg (ub p)]
theorem height_gap : A+12*R < p.d := by linarith [h.room,h.posR]
theorem margin : 2*R < p.d := by linarith [h.room,h.posR,h.positive]

end QuadSpace

end FoldManifolds

