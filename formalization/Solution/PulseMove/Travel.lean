module
public import Solution.PulseMove.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing at unequal hit times without an extra inverse norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}

def thermalFactor (p : Data) (L e t : ℝ) := Real.exp (rootRate p e L*(t-past p e))

theorem thermalFactor_pos (p : Data) (L e t : ℝ) : 0 < thermalFactor p L e t :=
  Real.exp_pos _

theorem AtRoot.two_labels (h : AtRoot p l pde K b C M δ N e H A κ' g')
    (hg : EntranceData p n κ) (h₀ : MatchedLabels p n e u u')
    (hr : HighRank p (d*2) U) (hd : 1/(n:ℝ)^d ≤ p.r)
    (ha : a ∈ Ioc 0 1) (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e))
    (hΔ : |s-t| ≤ a^2) (hz : rootRate p e (forceLip p l b C)*(2*a) ≤ 1)
    (hv : low p e v₀ = v₀) :
    ‖rootCol p n e A κ s u v₀-rootCol p pde e A κ' t u' v₀‖ ≤
    (sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u-u'‖) *
      thermalFactor p (forceLip p l b C) e t + moveCost (forceLip p l b C)*a) *
      ‖rootCol p pde e A κ' t u' v₀‖ := by
  have hh := (past_bounds p h.data.force.order e).2.le
  have hi : u' ∈ ballN pde (2*p.r) := ⟨clip_pde _,by linarith [h₀.right,h.data.root.radius]⟩
  obtain ⟨F,hF⟩ := h.motion hi h₀.low' (clip_pde v₀) hv
  have hx := h.inverse hi h₀.low' (clip_pde v₀) hv
    ⟨hh.trans (zero_le_one.trans ht.1),ht.2.le⟩
  have hy := h.data.same_column hg h.entrance h₀ hr
    ⟨hh.trans (zero_le_one.trans hs.1),hs.2.le⟩ hd hv
  rw [add_mul,mul_assoc _ (thermalFactor ..) _]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rootCol p pde e A κ' s u' v₀) _).trans
    (add_le_add (hy.trans (mul_le_mul_of_nonneg_left hx ?_)) (hF.shift ht hs ha hh hz hΔ))
  have := h.data.same_nn (U e)
  positivity

end FoldManifolds
