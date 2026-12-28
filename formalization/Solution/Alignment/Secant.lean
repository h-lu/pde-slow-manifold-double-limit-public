module
public import Solution.Alignment.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order cancellation at matched means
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

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

theorem slip_eq (hv : v ∈ Icc τ t) :
    bMean (Y v)-bMean (Z (φ v)) = timeSlip e φ v := by
  rw [h.first.clock_eq _ (h.low_time hv),h.second.clock_eq _ (h.high_time hv),clock,clock,timeSlip]
  ring

theorem centered_other (hv : v ∈ Icc τ t) (hw : |timeSlip e φ v| ≤ r) :
    ‖Z (φ v)-flatPair (aMean (Y v)) (bMean (Y v))‖ ≤ 2*r := by
  have hi := flat_distance (aMean (Z (φ v))) (bMean (Z (φ v))) (aMean (Y v)) (bMean (Y v))
  rw [sub_eq_zero.mpr (h.equal _ hv).symm,abs_zero,zero_add,abs_sub_comm,h.slip_eq hv] at hi
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((wave_bound _).trans (h.second.wave _ (h.high_time hv)).le) (hi.trans hw))

variable (M₀ : Margin z a r ι P₀' N H)
include M₀

theorem slow_size (hv : v ∈ Icc τ t) (_hW : W₀ ≤ r)
    (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀) (hw : InBounds p n s e P₀' N W₀ Y Z φ v) :
    ‖lower p s ((Y v).snd-(Z (φ v)).snd)‖ ≤ (P₀'+3)*W₀ := by
  exact (h.early_wave hv M₀.wave).trans (by linarith only [hw.slow,hw.late,hΔ])

theorem force_error (hv : v ∈ Icc τ t) (hW : W₀ ≤ r)
    (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀) (hw : InBounds p n s e P₀' N W₀ Y Z φ v) :
    ‖dFastLoad p n s e Y (Z ∘ φ) v -
      (horizontalSlope p (Y v) • fastDiff p n s Y (Z ∘ φ) v +
       clockSlope p (Y v) • seen p n s ((Y v).snd-(Z (φ v)).snd))‖ ≤ z.δ*W₀ := by
  have he := h.first.rate
  have hr := he.trans_le h.first.close_e
  have h₀ := h.low_time hv
  have h₁ := h.high_time hv
  obtain ⟨_,ha,hb,_⟩ := h.first.means _ h₀
  have hf := q.domain.secant_fast ((abs_of_pos he).trans_le h.first.small_e) ha
    (hb.trans (by linarith [q.domain.entry])) ((abs_of_pos he).trans_le
      (show e ≤ 2*r by linarith [h.first.close_e])) (h.first.region _ h₀) (h.second.region _ h₁)
    ((wave_bound _).trans ((h.first.wave _ h₀).le.trans (by linarith)))
    (h.centered_other hv (hw.late.trans hW)) h.pair.order n
  have hx := h.pair.measure_fast q.domain h₀ h₁
  have hy := h.slow_size M₀ hv hW hΔ hw
  have hu : ‖lower p s ((Y v).fst-(Z (φ v)).fst)‖+‖lower p s ((Y v).snd-(Z (φ v)).snd)‖ ≤
      (N+P₀'+4)*W₀ := by
    have hx' : ‖seen p n s ((Y v).fst-(Z (φ v)).fst)‖ ≤ N*W₀ := hw.fast
    linarith only [hx,hx',hΔ,hy]
  refine hf.trans ((mul_le_mul_of_nonneg_left hu (mul_nonneg q.domain.linear_pos.le
    (by positivity))).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right M₀.error ((abs_nonneg _).trans hw.late)

theorem mean_error (hv : v ∈ Icc τ t) (hW : W₀ ≤ r)
    (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀) (hw : InBounds p n s e P₀' N W₀ Y Z φ v) :
    |dFastLoad p n s e Y (Z ∘ φ) v 0-clockSlope p (Y v)*timeSlip e φ v| ≤ z.δ*W₀ := by
  have hi := (coord_le _ 0).trans (h.force_error M₀ hv hW hΔ hw)
  rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,fastDiff,seen_mean h.pair.order.2,
    seen_mean h.pair.order.2,lp.coeFn_sub,lp.coeFn_sub,Pi.sub_apply,Pi.sub_apply] at hi
  rw [← h.slip_eq hv]
  have h₁ : (Y v).fst 0-((Z ∘ φ) v).fst 0 = 0 := sub_eq_zero.mpr (h.equal _ hv)
  rw [h₁,mul_zero,zero_add] at hi
  exact hi

end Aligned

end FoldManifolds
