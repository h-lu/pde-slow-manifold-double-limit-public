module
public import Solution.Frequency.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordinary coefficient boxes with subquadratic logarithmic losses
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

variable {c₀ : ℕ → ℝ}

theorem Widths.lower (h : Widths c₀) (hσ : 0 < σ) :
    ∀ᶠ j in atTop, ∀ i, Neighbors i j → Real.exp (-σ*(i:ℝ)^2) ≤ c₀ i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.2.eventually (eventually_le_nhds hσ))
  filter_upwards [eventually_ge_atTop (N+2)] with j hj i hi
  have hp := h.1 i hi.first
  have hx := hN i (by have := hi.close; omega)
  have hr : 0 < (i:ℝ) := Nat.cast_pos.mpr hi.first
  have hz := (le_max_right _ _).trans ((div_le_iff₀ (by positivity)).mp hx)
  rw [one_div,Real.log_inv] at hz
  rw [← Real.le_log_iff_exp_le hp]
  linarith only [hz]

namespace TurnSample
variable (g : TurnSample p l b C M N D₀ H L B e σ j U η ε τ u)
include g

theorem label_coefficient (hu : U = sizeCap σ j) (hi : Neighbors i j)
    (hc : Real.exp (-σ*(i:ℝ)^2) ≤ c₀ i) :
    U*turnSize p e τ u j ≤ c₀ i * e^((4:ℝ)/3) := by
  have hj := g.elapsed.rank
  have hs := g.exponent
  have hb := g.budget.pos
  have he := g.rate.1
  have hh : U^3*turnSize p e τ u j ≤ c₀ i := by
    refine (mul_le_mul_of_nonneg_left g.elapsed.decay (by positivity : 0 ≤ U^3)).trans
      (le_trans ?_ hc)
    rw [hu,sizeCap,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    have h₁ : (i:ℝ)^2 ≤ (j:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi.below) _
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₁ hs.le,
      mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ σ*(j:ℝ)),g.margin]
  have hm : e^2 ≤ e^((4:ℝ)/3) :=
    (Real.rpow_natCast e 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge he g.rate.2 (by norm_num))
  have hd := turnSize_pos p e τ u j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm ((Real.exp_pos _).le.trans hc))
  rw [← div_le_iff₀ (by positivity : 0 < e^2),div_eq_mul_inv,← inv_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr he).le g.budget.inverse 2)
    (by positivity : 0 ≤ U*turnSize p e τ u j)).trans ((le_of_eq (by ring)).trans hh)

theorem in_box (hh : 1/2 < p.h) (hu : U = sizeCap σ j) (hi : Neighbors i j) (hR : ε ≤ R)
    (hc : Widths c₀) (hi' : Real.exp (-σ*(i:ℝ)^2) ≤ c₀ i)
    (ha : |a| ≤ U*turnSize p e τ u j) :
    a • modeLabel i ∈ boxInputs p R c₀ e := by
  refine ⟨?_,fun m hm => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,modeLabel_norm,mul_one]
    exact (ha.trans g.short_input.le).trans hR
  have he : ext (a • modeLabel i) = a • axis i :=
    (extLI.map_smul a _).trans (congrArg (a • ·) (modeLabel_ext hi.first))
  rw [he,coeff,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  next h =>
    subst m
    rw [mul_one,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_q _ _) (by linarith))).trans
        (ha.trans (g.label_coefficient hu hi hi'))
  rw [mul_zero,mul_zero,abs_zero]
  exact (mul_pos (hc.1 m hm) (Real.rpow_pos_of_pos g.rate.1 _)).le

end TurnSample

end FoldManifolds

