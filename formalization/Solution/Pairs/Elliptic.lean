module
public import Solution.Pairs.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second order elliptic response from the shifted variational equation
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
variable {P P' v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

def rootQuadratic (p : Data) (n : ℕ) (k : Critical) (w v : W) :=
  inverseRoot p n (secondX p p.R.f 0 (rootState p)
    (fderiv ℝ (pairLift p n k) 0 w) (fderiv ℝ (pairLift p n k) 0 v))

def seedError (p : Data) (N H : ℝ) := inverseRow p 0 *
  (H*(rootLip p+1)^2*(rootLip p+1)+H*seedBend p N*(rootLip p+1)+
    H*(rootLip p+1)*seedBend p N)

theorem RootDomain.load_identity (h : RootDomain p δ) (hx : x ∈ ball (rootState p) δ)
    (y : E) :
    fderiv ℝ (rootLoad p) x y =
      fderiv ℝ (composeX p p.R.f 0) x y - pb p • y.fst := by
  have hd := ((h.smooth x hx).differentiableAt (by simp)).hasFDerivAt.sub
    (pb p • fastCL).hasFDerivAt
  change fderiv ℝ ((composeX p p.R.f 0) - ⇑(pb p • fastCL)) x y = _
  rw [hd.fderiv]; rfl

theorem Sections.inverse_sub (hs : Sections p) (n : ℕ) (x y : X) :
    inverseRoot p n x-inverseRoot p n y = inverseRoot p n (x-y) := by
  simpa only [one_smul] using hs.inverse_linear n x y 1

namespace RootStability
variable (h : RootStability p δ N) (hg : EntranceData p n k)
include h hg

theorem row_change (hw : ‖w‖ < 2*p.r) (v : W) :
    let J := fderiv ℝ (composeX p p.R.f 0)
    let V := fderiv ℝ (pairLift p n k) w v
    fderiv ℝ (baseLift p n k) w v-fderiv ℝ (baseLift p n k) 0 v =
      inverseRoot p n (J (pairLift p n k w) V-J (rootState p) V) := by
  intro J V
  have hv : fderiv ℝ (rootLoad p) (rootState p) (fderiv ℝ (pairLift p n k) 0 v) =
      fderiv ℝ (rootLoad p) (rootState p) V := by
    rw [h.sections.root_linear h.order h.length,h.sections.root_linear h.order h.length]
    simp only [V,pairLift_derivative hg h.null_ball,pairLift_derivative hg hw,pt_snd]
  refine h.sections.inverse_eq (fun j => ?_)
  rw [lp.coeFn_sub,Pi.sub_apply,mul_sub,h.linear_row hg hw,h.linear_row hg h.null_ball,
    pairLift_zero hg,hv,← Pi.sub_apply,← lp.coeFn_sub,← P_sub,
    h.load_identity (x := pairLift p n k w) (h.inside hg (clip_mem_ballN n hw)),h.load_identity (mem_ball_self h.pos),
    sub_sub_sub_cancel_right]

variable (q : CubicForces p l K b C M D₀ H)
include q

theorem seed_expansion (hw : ‖w‖ < 2*p.r) (hr : (rootLip p+1)*‖w‖ ≤ p.d) (v : W) :
    ‖fderiv ℝ (baseLift p n k) w v-fderiv ℝ (baseLift p n k) 0 v-rootQuadratic p n k w v‖ ≤
      seedError p N H * ‖w‖^2 * ‖v‖ := by
  have hr' := h.pair_region hg q.toForceJets h.null_ball (by
    rw [norm_zero,mul_zero]; exact q.scale.le)
  rw [pairLift_zero hg] at hr'
  have ht := q.expansion q.budget4.scalar.1 hr' (h.pair_region hg q.toForceJets hw hr)
    (fderiv ℝ (pairLift p n k) 0 v) (fderiv ℝ (pairLift p n k) w v) (fderiv ℝ (pairLift p n k) 0 w)
  have hf := (fderiv ℝ (pairLift p n k) w-fderiv ℝ (pairLift p n k) 0).le_of_opNorm_le
    (h.pair_change hg hw h.null_ball) v
  rw [sub_apply,sub_zero] at hf
  have hx := h.pair_ball hg hw
  have hy := h.pair_norm hg hw v
  have hz := h.pair_norm hg h.null_ball w
  have he := h.pair_remainder hg hw
  have hi := q.big.le
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) hi) hy (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left he hi) hy (norm_nonneg _)
    (mul_nonneg hi ((norm_nonneg _).trans he))
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hz hi) hf (norm_nonneg _)
    (mul_nonneg hi ((norm_nonneg _).trans hz))
  rw [h.row_change hg hw,rootQuadratic,h.sections.inverse_sub]
  exact (h.sections.inverse_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (ht.trans (add_le_add (add_le_add h₁ h₂) h₃)) (h.sections.inverse_pos _).le).trans_eq
      (by unfold seedError; ring))

end RootStability

end FoldManifolds
