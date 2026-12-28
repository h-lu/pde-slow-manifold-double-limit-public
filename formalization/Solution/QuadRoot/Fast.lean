module
public import Solution.QuadRoot.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of the elliptic perturbation in the full observation range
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

def entryLoss (p : Data) :=
  2*(productScale p*2*rootLip p^2 + 4*productScale p)/entryGap p

theorem baseDev_zero (hg : EntranceData p n κ₀) : baseDev p n κ₀ 0 = 0 := by
  simp only [baseDev,baseLift,Function.comp_apply,clip_zero,hg.zero,sub_self]

theorem RootDomain.baseDev_bound (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) : ‖baseDev p n κ₀ c‖ ≤ rootLip p*‖c‖ := by
  have hi := g.lift_lip hg hc (w' := 0) (by rw [norm_zero]; linarith [g.radius])
    (s := p.h) ⟨by linarith [g.order],le_rfl⟩
  simpa only [baseDev,lower_self,norm_ext,sub_zero,baseLift,Function.comp_apply,clip_zero,
    hg.zero] using hi

namespace QuadCase
variable (h : QuadCase p)
include h

theorem loss_nn : 0 ≤ entryLoss p := by
  have hp := h.pos
  have hs := productScale_nonneg p
  unfold entryLoss
  positivity

theorem entry_change (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) (hi : i ∈ Icc (-p.h) p.h) (v₀ : W) :
    ‖lower p i (entryColumn p n κ₀ c v₀ - entryColumn p n κ₀ 0 v₀)‖ ≤
      entryLoss p * ‖c‖ * ‖lower p i (ext v₀)‖ := by
  have hl := h.entry_row g hg (c := 0) (by rw [norm_zero]; linarith [g.radius]) v₀
  have hd := EntryRow.change h hl (h.entry_row g hg hc v₀) 1
  rw [baseDev_zero hg,sub_zero,one_smul,one_smul,one_smul,initialForce,initialForce,
    clip_zero,ext_zero,show fastProduct p n 0 (ext (clip n v₀)) = 0 from by
      rw [fastProduct,show mulX p 0 (ext (clip n v₀)) = 0 from
        DFunLike.congr_fun (productCL h.hh h.length).map_zero _,P_zero],
    smul_zero,sub_zero,sub_right_comm,sub_self,zero_sub,← sub_eq_add_neg] at hd
  have hh := EntryRow.coercive h hd hi (by rw [norm_zero,mul_zero]; exact h.pos.le)
  conv_rhs at hh => rw [lower_sub p hi.2,lower_smul hi.2]
  have ha := hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)] at ha
  have hp := productScale_nonneg p
  have hq : 0 ≤ rootLip p := zero_le_one.trans g.lip
  unfold entryLoss
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ h.pos,mul_comm _ (entryGap p)]
  refine ha.trans (le_trans (b := 2*(productScale p*(2*(rootLip p*‖c‖))*
    (rootLip p*‖lower p i (ext v₀)‖) + 4*(productScale p*‖c‖*‖lower p i (ext v₀)‖)))
    (mul_le_mul_of_nonneg_left
    (add_le_add ((fastProduct_lower h.hh h.length hi _ _).trans ?_)
      (mul_le_mul_of_nonneg_left ((fastProduct_lower h.hh h.length hi _ _).trans ?_)
        (by norm_num))) (by norm_num)) ?_)
  · rw [fastSlope_norm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.baseDev_bound hg hc) (by norm_num)) hp)
      (g.derivative hg hc hi v₀) (norm_nonneg _) (by positivity)
  · rw [norm_ext]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_clip_le n c) hp)
      (lower_ext_clip hi.2 n v₀) (norm_nonneg _) (by positivity)
  · exact le_of_eq (by ring)

end QuadCase

end FoldManifolds
