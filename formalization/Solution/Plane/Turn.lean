module
public import Solution.Plane.Determinant
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the mixed wave to a tangent range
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

variable {U : ℝ} {P Q : Col} {α₀ : ℝ}

structure Observation (p : Data) (e τ u T a η : ℝ) (j : ℕ) (t : ℝ) : Prop where
  time : t ∈ Ioo τ T
  close : |t-u| ≤ spacing j*layerTime p e j
  hidden : attenuation e (μ p j) (t-τ) ≤ η*a
  high : highFade p e j (t-τ) ≤ η

def turnLoss (U η : ℝ) := 2*(U^2)^2*(4*U*η)

namespace WitnessPulse
variable (g : WitnessPulse p n l K b C M e τ T δ N D₀ H A k i j Y L B u)
include g

variable (h : TurnBudget p l b C M N D₀ H L B e j U)
include h

variable (ha : 0 < a) (hw : a < 2*p.r) (hr : (rootLip p+1)*a ≤ p.d)
  (hs : ∀ t ∈ Icc τ T, |A t|+freeCost p l b C e*a < p.d)
  (ha' : a ≤ η) (ho : Observation p e τ u T a η j t)
include ha hw hr hs ha' ho

theorem primary :
    ‖freeColumn p n e τ (A τ) k (a • modeLabel i) (modeLabel j) t -
      a • pickRow (beat i j) (Y t)‖ ≤ 3*U*η*a := by
  have ht := Ioo_subset_Icc_self ho.time
  let v := freeColumn p n e τ (A τ) k (a • modeLabel i) (modeLabel j) t
  let x := pureColumn p n e τ A k (modeLabel j) t
  let y := pickRow (beat i j) (Y t)
  have hu := h.pos
  have h₁ : ‖v-x-a • Y t‖ ≤ U*(η*a) := by
    refine (g.expansion ha.le hw hr hs ht).trans ?_
    exact mul_le_mul h.taylor ((sq a).trans_le (mul_le_mul_of_nonneg_right ha' ha.le))
      (sq_nonneg _) hu.le
  have h₂ : ‖x‖ ≤ U*(η*a) := (g.single_bound g.second g.right ht).trans
    (mul_le_mul h.line ho.hidden (attenuation_pos _ _ _).le hu.le)
  have h₃ : ‖a • (Y t-y)‖ ≤ a*(U*η) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left ((g.sum_decay g.tests.toHighZone g.near ht).trans
      (mul_le_mul (g.mixed_bound h) ho.high (highFade_pos _ _ _ _).le hu.le)) ha.le
  change ‖v-a • y‖ ≤ _
  rw [show v-a • y = (v-x-a • Y t)+x+a • (Y t-y) by rw [smul_sub]; abel]
  exact (norm_add_le _ _).trans (by linarith only [h₃,h₁,h₂,norm_add_le (v-x-a • Y t) x])

variable {V₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] {D' : V₀ →L[ℝ] E}

theorem realize (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (hx : ∃ v, ‖D' v-freeColumn p n e τ (A τ) k (a • modeLabel i) (modeLabel j) t‖ ≤ U*η*a)
    (hy : (beat i j = 0 ∧ β = 0) ∨
      ∃ w, ‖D' w-partnerColumn p n e τ A k (beat i j) (a • modeLabel i) t‖ ≤ U*η) :
    ∃ v, ‖D' v-singlePair (beat i j) α β‖ ≤ turnLoss U η := by
  have ht := Ioo_subset_Icc_self ho.time
  have hu := h.pos
  have he := ha.trans_le ha'
  refine (g.ideal h ht ho.close).near (by positivity : 0 ≤ 4*U*η) hα hβ ?_ ?_
  · obtain ⟨v,hv⟩ := hx
    let x := freeColumn p n e τ (A τ) k (a • modeLabel i) (modeLabel j) t
    let y := pickRow (beat i j) (Y t)
    have hb : ‖D' v-a • y‖ ≤ 4*U*η*a := (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      ((add_le_add hv (g.primary h ha hw hr hs ha' ho)).trans_eq (by ring))
    refine ⟨a⁻¹ • v,?_⟩
    change ‖D' (a⁻¹ • v)-y‖ ≤ _
    rw [map_smul,← inv_smul_smul₀ ha.ne' y,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
    exact hb.trans_eq (mul_comm _ _)
  rcases hy with ⟨hz,hβ'⟩|⟨w,hw'⟩
  · exact Or.inl ⟨by rw [hz]; exact g.slow_zero ht,hβ'⟩
  refine Or.inr ⟨w,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hw' (g.partner_change h ha.le hw ho.time)).trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_left ha' hu.le,mul_pos hu he]

theorem covers (hx : ∃ v, ‖P v-freeColumn p n e τ (A τ) k (a • modeLabel i) (modeLabel j) t‖ ≤ U*η*a)
    (hy : ∃ w, ‖P w-partnerColumn p n e τ A k (beat i j) (a • modeLabel i) t‖ ≤ U*η) :
    CoversRow P (beat i j) (turnLoss U η) :=
  fun _ _ hα hβ => g.realize h ha hw hr hs ha' ho hα hβ hx (Or.inr hy)

end WitnessPulse

end FoldManifolds

