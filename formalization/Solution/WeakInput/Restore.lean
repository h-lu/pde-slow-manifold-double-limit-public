module
public import Solution.WeakInput.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inferring the inner labels from the next larger band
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

theorem slowDist_displace (hi : i ≤ p.h) (m : ℕ) (a b x y : X) :
    slowDist p i m a b ≤ slowDist p i m (a-b) (x-y) + slowDist p i m x y := by
  simp only [slowDist,lower_sub _ hi,P_sub]
  exact norm_le_norm_sub_add _ _

namespace InputPair
variable (q : InputPair p l n K b C e E₀ c i S w v₀ v₁)
include q


theorem restore (hk : J p e ≤ k₀) (hkm : 2*k₀ ≤ m) (hmn : 2*m ≤ n) :
    labelDist p i k₀ v₀ v₁ ≤
      2*(E₀*logLoss p k₀*labelDist p i m v₀ v₁ +
        discardBound p l b C e E₀*(m:ℝ)^(i-p.h-2)) := by
  have h₀ := (J_pos p e).trans_le hk
  have hm : k₀ ≤ m := by omega
  have hv : v₀ ∈ ballN pde (2*p.r) := ⟨clip_pde _,(q.initial.wide q.radius).2⟩
  have hw := q.limit.wide q.radius
  have hh := q.chart.change k₀ hk _ (clip_further hv m) _ (clip_further hw m)
  rw [clip_nest h₀ hm,clip_nest h₀ hm] at hh
  have hx := q.chart.inverse k₀ _ (clip_further hv _) (clip_idem k₀ _)
    _ (clip_further hw _) (clip_idem k₀ _)
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (slowDist_displace q.order.2 _ _ _ _ _).trans
    (add_le_add hh (q.trimmed (hk.trans hm) hmn h₀ hkm))

end InputPair

end FoldManifolds

