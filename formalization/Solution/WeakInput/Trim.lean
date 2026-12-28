module
public import Solution.WeakInput.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank comparison on a common supported label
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

namespace InputPair
variable (q : InputPair p l n K b C e E₀ c i S w v₀ v₁)
include q


theorem bound_pos : 0 ≤ discardBound p l b C e E₀ := by
  have := q.domain.tailPrice_nn q.ep.1.le q.cost
  have := q.radius
  have := q.cost
  unfold discardBound
  positivity

theorem trimmed (hm : J p e ≤ m) (hmn : 2*m ≤ n) (hk : 0 < k₀) (hkm : 2*k₀ ≤ m) :
    slowDist p i k₀ (entrySlow (S.m e pde) (clip m v₀))
      (entrySlow (S.m e pde) (clip m v₁)) ≤
      discardBound p l b C e E₀ * (m:ℝ)^(i-p.h-2) := by
  have hi := q.order
  have hv := q.initial.wide q.radius
  have hw := q.limit.wide q.radius
  have h₁ := (q.laws n).1.discard q.domain q.ep q.cost (q.laws n).2 hv hi hm hk hkm
  have h₂ := (q.laws pde).1.discard q.domain q.ep q.cost (q.laws pde).2 hw hi hm hk hkm
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := q.domain.entry; have := q.ep.1; unfold horizon; positivity⟩
  have hmn' : m ≤ n := by omega
  have h₃ := (q.rank (hm.trans hmn') (par 0 (clip m v₀)) ⟨ht,clip_further hv _⟩
    i hi).2 m hm hmn (clip_idem _ _)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (Nat.cast_pos.mpr ((J_pos _ _).trans_le hm)) (Nat.cast_le.mpr hmn')
    (by linarith [hi.2])) q.cost)
  have h₅ := (slowDist_le hi.2 k₀ _ _).trans h₄
  let u := entrySlow (S.m e n) (clip m v₀)
  let y := entrySlow (S.m e n) v₀
  let y' := entrySlow (S.m e pde) v₁
  refine (slowDist_tri hi.2 k₀ _ u _).trans ?_
  rw [slowDist_comm hi.2 _ _ u]
  refine (add_le_add (d := tailPrice p l b C e E₀ * (m:ℝ)^(i-p.h-2)*‖v₀‖ +
    tailPrice p l b C e E₀ * (m:ℝ)^(i-p.h-2)*‖v₁‖) h₅ ((slowDist_tri hi.2 _ _ y _).trans ?_)).trans ?_
  · rw [slowDist_comm hi.2 _ _ y]
    refine add_le_add h₁ ((slowDist_tri hi.2 _ _ y' _).trans ?_)
    unfold y y'
    rw [q.initial.common q.limit hi.2 hk (by omega),zero_add]
    exact h₂
  · have hP := q.domain.tailPrice_nn q.ep.1.le q.cost
    have h₆ : 0 ≤ tailPrice p l b C e E₀*(m:ℝ)^(i-p.h-2) := by positivity
    unfold discardBound
    linarith only [mul_le_mul_of_nonneg_left q.initial.mem.2.le h₆,
      mul_le_mul_of_nonneg_left q.limit.mem.2.le h₆]

end InputPair

end FoldManifolds
