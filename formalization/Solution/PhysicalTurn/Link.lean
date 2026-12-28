module
public import Solution.PhysicalTurn.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform comparison at equal times for the retained rank or the PDE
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
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

theorem MatchedLabels.keep (h : MatchedLabels p n e u u') (hm : m = n ∨ m = pde)
    (hv : FoldManifolds.low p e v₀ = v₀) : clip m v₀ = v₀ := by
  rcases hm with rfl|rfl
  · exact clip_low h.ge hv
  · exact clip_pde _

theorem HeatFamily.edges (h : HeatFamily p l K b C M δ N e H S)
    (h₀ : MatchedLabels p n e u u') (hm : m = n ∨ m = pde)
    (hr : HighRank p (d*2) U) (hd : 1/(n:ℝ)^d ≤ p.r) (ht : t ∈ stepInterval p e) :
    let D₀ := sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u-u'‖)
    ‖rootPath p n e (S.A e) (S.crit n) u t - rootPath p m e (S.A e) (S.crit m) u' t‖ ≤ D₀ ∧
    ∀ v, low p e v = v →
      ‖rootCol p n e (S.A e) (S.crit n) t u v -
        rootCol p m e (S.A e) (S.crit m) t u' v‖ ≤ D₀*‖v‖ := by
  have h₁ := (h.data n).data
  have h₂ := (h.data n).entrance
  rcases hm with hm|hm <;> subst m
  · have hu : ‖u‖ < 2*p.r := by linarith [h₀.left,h₁.root.radius]
    have hv : ‖u'‖ < 2*p.r := by linarith [h₀.right,h₁.root.radius]
    have hb := h₁.root.bend_nn h₁.force h₁.launch
    have hf := h₁.root.free_pos l b C e
    have hw := abs_nonneg (U e)
    have hx : ‖u-u'‖ ≤ 1/(n:ℝ)^d+‖u-u'‖ := le_add_of_nonneg_left (by positivity)
    refine ⟨(h₁.root.free_value h₁.force h₁.launch h₂ (S.A e (past p e)) hu hv ht).trans
      (mul_le_mul (by unfold sameCost; linarith) hx (norm_nonneg _) (h₁.same_nn _)),?_⟩
    intro v _
    exact (h₁.root.free_change h₁.force h₁.launch h₂ (S.A e (past p e)) hu hv v ht).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (by unfold sameCost; linarith) hx (norm_nonneg _) (h₁.same_nn _)) (norm_nonneg _))
  · exact ⟨h₁.same_value h₂ (h.data pde).entrance h₀ hr ht,
      fun _ hv => h₁.same_column h₂ (h.data pde).entrance h₀ hr ht hd hv⟩

end FoldManifolds
