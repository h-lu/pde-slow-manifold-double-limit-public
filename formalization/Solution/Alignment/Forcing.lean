module
public import Solution.Alignment.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time correction in the projected equation and strict signs on the clock barriers
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}

theorem InCone.norm_le (hx : InCone c ι x) (hc : 0 < c) (hι : ι ≤ 1) : ‖x‖ ≤ 2*x 0 := by
  have hi := split_norm x
  have hh := hc.trans hx.1
  rw [abs_of_pos hh] at hi
  linarith only [hi,hx.2,mul_le_of_le_one_left hh.le hι]

theorem norm_residual (hr : ‖x-(a • y+b • x')‖ ≤ R) (ha : |a| ≤ A) (hb : |b| ≤ V)
    (hy : ‖y‖ ≤ H) (hz : ‖x'‖ ≤ L) :
    ‖x‖ ≤ A*H+V*L+R := by
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hr (norm_add_le _ _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_comm R]
  exact add_le_add (add_le_add (mul_le_mul ha hy (norm_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hz (norm_nonneg _) ((abs_nonneg _).trans hb))) le_rfl

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

variable (M₀ : Margin z a r ι P₀' N H)
include M₀

theorem correction (hv : v ∈ Icc τ t) :
    ‖(matchedSpeed p n m e Y Z φ v-1) • seen p n s (fastVelocity p m e Z (φ v))‖ ≤
      2*|dFastLoad p n s e Y (Z ∘ φ) v 0| := by
  have hp := h.second.speed_pos (h.other hv)
  have hi := (seen_le h.pair.order.2 n _).trans
    ((h.second.cone _ (h.other hv)).norm_le (mul_pos z.positive h.first.rate) M₀.width)
  rw [norm_smul,Real.norm_eq_abs,h.ratio hv,abs_div,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hi (div_nonneg (abs_nonneg _) hp.le)).trans_eq ?_
  change _*(2*meanSpeed p m e Z (φ v)) = _
  field_simp

theorem clock_control (hv : v ∈ Icc τ t) (hW : W₀ ≤ r)
    (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀) (hw : InBounds p n s e P₀' N W₀ Y Z φ v) :
    |dFastLoad p n s e Y (Z ∘ φ) v 0| ≤ (q.C+z.δ)*W₀ := by
  have hi := h.mean_error M₀ hv hW hΔ hw
  have hc := (h.first.slopes (h.low_time hv)).2.1
  have hj := mul_le_mul hc hw.late (abs_nonneg _) q.domain.budget.2.1.le
  rw [← abs_mul] at hj
  rw [abs_le] at hi hj ⊢
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]

theorem load_bound (hv : v ∈ Icc τ t) (hW : W₀ ≤ r)
    (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀) (hw : InBounds p n s e P₀' N W₀ Y Z φ v) :
    ‖matchedLoad p n m s e Y Z φ v‖ ≤ μ p 1*(N*W₀) := by
  obtain ⟨hu,hc,_⟩ := h.first.slopes (h.low_time hv)
  have hy := (seen_bound p n s _).trans (h.slow_size M₀ hv hW hΔ hw)
  have hf := norm_residual (h.force_error M₀ hv hW hΔ hw) hu hc hw.fast hy
  have hi := (h.correction M₀ hv).trans (mul_le_mul_of_nonneg_left
    (h.clock_control M₀ hv hW hΔ hw) zero_le_two)
  have hp := (abs_nonneg _).trans hw.late
  have hg : 2*q.block.L ≤ μ p 1 := by linarith [z.vertical.gap,z.vertical.rate]
  refine (norm_sub_le _ _).trans ((add_le_add hf hi).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right M₀.absorb hp,mul_le_mul_of_nonneg_right hg
    (mul_nonneg (zero_le_one.trans M₀.fast) hp)]

theorem clock_sign (hv : v ∈ Icc τ t) (hW : W₀ ≤ r)
    (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀) (hw : InBounds p n s e P₀' N W₀ Y Z φ v) (hp : 0 < W₀) :
    (timeSlip e φ v = W₀ → e*(matchedSpeed p n m e Y Z φ v-1) < 0) ∧
    (timeSlip e φ v = -W₀ → 0 < e*(matchedSpeed p n m e Y Z φ v-1)) := by
  have hi := abs_le.mp (h.mean_error M₀ hv hW hΔ hw)
  have hd := mul_le_mul_of_nonneg_right (h.first.slopes (h.low_time hv)).2.2 hp.le
  have hs := h.second.speed_pos (h.other hv)
  rw [h.ratio hv]
  constructor
  · intro he
    rw [he] at hi
    exact mul_neg_of_pos_of_neg h.first.rate (div_neg_of_neg_of_pos
      (by linarith only [hi.2,hd,mul_pos z.vertical.positive hp]) hs)
  · intro he
    rw [he] at hi
    exact mul_pos h.first.rate (div_pos
      (by linarith only [hi.1,hd,mul_pos z.vertical.positive hp]) hs)

end Aligned

end FoldManifolds
