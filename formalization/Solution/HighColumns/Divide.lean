module
public import Solution.HighColumns.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of arbitrarily high rank decay to the first label variation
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
namespace ColumnData
variable (h : ColumnData p l K b C M δ N e A) (hg : EntranceData p n κ)
include h hg

variable (hg' : EntranceData p pde κ') (hn : J p e ≤ n) (ht : t ∈ stepInterval p e)
  (hu : ‖u‖ < p.r) (hl : low p e u = u) (hr : HighRank p (d*2) U)
  (hd : 1/(n:ℝ)^d ≤ p.r)
include hg' hn ht hu hl hr hd

theorem unit_rank (hv : ‖u'‖ = 1) (hv' : low p e u' = u') :
    ‖rootCol p n e A κ t u u' - rootCol p pde e A κ' t u u'‖ ≤
      2*(freeBend p l b C M N e+U e)*(1/(n:ℝ)^d) := by
  let a := 1/(n:ℝ)^d
  have hn' := (J_pos _ _).trans_le hn
  have ha : 0 < a := by unfold a; positivity
  have hi : ‖a • u'‖ = a := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg ha.le]
  have hv₀ : ‖u + a • u'‖ < 2*p.r :=
    (norm_add_le _ _).trans_lt (by rw [hi]; change a ≤ p.r at hd; linarith)
  have hu₀ : ‖u‖ < 2*p.r := by linarith [h.root.radius]
  have aux (v : W) (hv : ‖v‖ < 2*p.r) (hm : low p e v = v) :
      ‖rootPath p n e A κ v t - rootPath p pde e A κ' v t‖ ≤ U e*a^2 := by
    refine (hr (h.start hg ⟨clip_low hn hm,hv⟩ hm)
      (h.start hg' ⟨clip_pde _,hv⟩ hm) hn' _ ht).trans_eq ?_
    rw [pow_mul,show a = 1/(n:ℝ)^d from rfl,div_pow,one_pow,← mul_one_div]
  have h₀ := h.taylor hg hu₀ hv₀ ht
  have h₁ := h.taylor hg' hu₀ hv₀ ht
  rw [add_sub_cancel_left,hi] at h₀ h₁
  exact derivative_at_step _ _ _ _ _ _ ha h₀ h₁
    (aux _ hv₀ (low_move hl hv' _)) (aux _ hu₀ hl)

theorem rank (hv : low p e u' = u') :
    ‖rootCol p n e A κ t u u' - rootCol p pde e A κ' t u u'‖ ≤
      2*(freeBend p l b C M N e+U e)/(n:ℝ)^d*‖u'‖ := by
  by_cases hz : u' = 0
  · simp [hz]
  obtain ⟨v,hv',hi,hv''⟩ := normalized_direction _ hz
  have hh := h.unit_rank hg hg' hn ht hu hl hr hd hv' (hi _ hv)
  have hx := mul_le_mul_of_nonneg_left hh (norm_nonneg u')
  calc
    _ = ‖‖u'‖ • (rootCol p n e A κ t u v-rootCol p pde e A κ' t u v)‖ := by
      rw [smul_sub,← map_smul,← map_smul,hv'']
    _ ≤ _ := by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]; exact hx.trans_eq (by ring)

end ColumnData

end FoldManifolds

