module
public import Solution.Variation.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for a response with prescribed distinguished data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

namespace Drive

variable (h : Drive p e j L R D τ x M N b F X₀ af as₀)
  (g : ResponseGate p e j L R H D)
include h g

theorem uniform (ht : t ∈ stepInterval p e) : ‖X₀ t‖ ≤ D^17 * M := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨τ,h.time⟩ h.continuous.norm.continuousOn
  have hu (r) (hr : r ∈ stepInterval p e) : ‖X₀ r‖ ≤ ‖X₀ s‖ := hm hr
  exact (hu _ ht).trans (h.absorb g (norm_nonneg _) (h.full g (norm_nonneg _) hu hs))

theorem allowance {n : ℕ} (hn : n ≤ 14) :
    D^n * spread p j (D^17*M) M b ≤ D^32*M*rowDecay p j + D^32*b := by
  have hM := h.nonneg
  have hD := g.pos
  have hb := h.external
  have hp := rowDecay_pos p g.row
  have ha : D^17*M+M ≤ D^18*M := by
    have h₀ := g.pow_mono hM (by decide : 0 ≤ 17)
    rw [pow_zero,one_mul] at h₀
    exact (by linarith : D^17*M+M ≤ 2*(D^17*M)).trans (g.pow_budget (by norm_num) hM 17)
  unfold spread
  rw [mul_add]
  refine add_le_add ?_ (g.pow_mono hb (hn.trans (by decide)))
  rw [mul_left_comm,mul_comm (D^32*M)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ D^n)).trans ?_
  rw [← mul_assoc,← pow_add]
  exact g.pow_mono hM (by omega)

theorem offRows (ht : t ∈ stepInterval p e) :
    OffRows p e j (D^32*M) (D^32*b) (X₀ t) := by
  have hM := h.nonneg
  have hD := g.pos
  have ha : 0 ≤ D^17*M := by positivity
  have hp := h.packets g ha (fun _ => h.uniform g) ht
  have hl : D^3*(D^17*M+M) ≤ D^32*M := by
    have h₀ := g.pow_mono hM (by decide : 0 ≤ 17)
    rw [pow_zero,one_mul] at h₀
    have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ D^3)
    have h₂ : 2*(D^20*M) ≤ D^21*M := g.pow_budget (by norm_num) hM 20
    linarith only [h₁,h₂,g.pow_mono hM (by decide : 21 ≤ 32)]
  exact ⟨(h.near g ha (fun _ => h.uniform g) ht).trans (h.allowance g (by decide)),
    hp.1.mono g.ep.le hl,hp.2.mono g.ep.le hl⟩

theorem principal (ht : t ∈ stepInterval p e) :
    |(X₀ t).snd j| ≤ 2*H*(|x|+N)+(D^32*M*rowDecay p j+D^32*b) := by
  have hd := g.pos
  have hm := h.nonneg
  exact (h.distinguished g (by positivity) (fun _ => h.uniform g) ht).trans
    (add_le_add le_rfl (h.allowance g (by decide)))

omit g in
theorem datum : (X₀ τ).snd j = x := by
  rw [h.response,mixedInverse,linearMixed_at p e τ j x h.time h.cont,response_initial]

end Drive

end FoldManifolds
