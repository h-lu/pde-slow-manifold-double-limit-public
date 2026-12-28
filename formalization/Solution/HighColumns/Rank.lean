module
public import Solution.HighColumns.Divide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-time control for different low labels in two ranks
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

structure MatchedLabels (p : Data) (n : ℕ) (e : ℝ) (u u' : W) : Prop where
  ge : J p e ≤ n
  left : ‖u‖ < p.r
  right : ‖u'‖ < p.r
  low : low p e u = u
  low' : FoldManifolds.low p e u' = u'

def sameCost (p : Data) (l : ℕ) (b C M N e D₀ : ℝ) :=
  2*(freeBend p l b C M N e + |D₀|) + freeCost p l b C e

theorem Moderate.same (hU : Moderate p U) (h : ForceJets p l K b C M)
    (hB : 1 ≤ p.B) (N : ℝ) :
    Moderate p (fun e => sameCost p l b C M N e (U e)) := by
  have ht := entry_frequency hB
  have hu : Moderate p (fun e => |U e|) :=
    fun a ha => (hU a ha).mono fun e he => by rwa [abs_abs]
  exact ((Moderate.const hB 2).mul (Moderate.plus (ht.change h N) hu hB)).plus (ht.free h) hB

namespace ColumnData
variable (h : ColumnData p l K b C M δ N e A) (hg : EntranceData p n κ)
include h hg

variable (hg' : EntranceData p pde κ') (h₀ : MatchedLabels p n e u u')
  (hr : HighRank p (d*2) U) (ht : t ∈ stepInterval p e)
include hg' h₀ hr ht

omit hg hg' h₀ hr ht in
theorem same_nn (D₀ : ℝ) : 0 ≤ sameCost p l b C M N e D₀ := by
  have := h.root.bend_nn h.force h.launch
  have := h.root.free_pos l b C e
  unfold sameCost
  positivity

theorem same_value :
    ‖rootPath p n e A κ u t - rootPath p pde e A κ' u' t‖ ≤
    sameCost p l b C M N e (U e) * (1/(n:ℝ)^d+‖u-u'‖) := by
  have hn := (J_pos _ _).trans_le h₀.ge
  have hu : ‖u‖ < 2*p.r := by linarith [h₀.left,h.root.radius]
  have hv : ‖u'‖ < 2*p.r := by linarith [h₀.right,h.root.radius]
  have hi := hr (h.start hg ⟨clip_low h₀.ge h₀.low,hu⟩ h₀.low)
    (h.start hg' ⟨clip_pde _,hu⟩ h₀.low) hn t ht
  have hc := h.root.free_value h.force h.launch hg' (A (past p e)) hu hv ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rootPath p pde e A κ' u t) _).trans
    ((add_le_add hi hc).trans ?_)
  have hf := h.root.free_pos l b C e
  have hb := h.root.bend_nn h.force h.launch
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (by unfold sameCost; linarith [abs_nonneg (U e)]) (norm_nonneg _))
  rw [mul_one_div]
  exact div_le_div₀ (h.same_nn _) (by unfold sameCost; linarith [le_abs_self (U e),abs_nonneg (U e)])
    (by positivity) (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (show d ≤ d*2 by omega))

theorem same_column (hd : 1/(n:ℝ)^d ≤ p.r) (hv : low p e v₀ = v₀) :
    ‖rootCol p n e A κ t u v₀ - rootCol p pde e A κ' t u' v₀‖ ≤
    sameCost p l b C M N e (U e) * (1/(n:ℝ)^d+‖u-u'‖) * ‖v₀‖ := by
  have hu : ‖u‖ < 2*p.r := by linarith [h₀.left,h.root.radius]
  have hu' : ‖u'‖ < 2*p.r := by linarith [h₀.right,h.root.radius]
  have hi := h.rank hg hg' h₀.ge ht h₀.left h₀.low hr hd hv
  have hc := h.root.free_change h.force h.launch hg' (A (past p e)) hu hu' v₀ ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rootCol p pde e A κ' t u v₀) _).trans
    ((add_le_add hi hc).trans ?_)
  have hf := h.root.free_pos l b C e
  have hb := h.root.bend_nn h.force h.launch
  have hn := (J_pos _ _).trans_le h₀.ge
  rw [← add_mul,mul_add (sameCost ..),mul_one_div,div_eq_mul_inv,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold sameCost
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (U e)]) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (U e)]) (norm_nonneg _))

end ColumnData

end FoldManifolds
