module
public import Solution.Jet.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform second-order remainder of the force on a perturbed column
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


def stageError (U V H : ℝ) := 2*(H*U^2*U+H*V*U+H*U*V)

theorem combine_remainders (hU : 0 ≤ K) (hV : 0 ≤ M) (hH : 0 ≤ H)
    (hx : ‖x‖ ≤ K*‖w‖) (hz : ‖x-x₁‖ ≤ M*‖w‖^2)
    (hy : ‖y‖ ≤ K*‖v‖) (hw : ‖x₁‖ ≤ K*‖w‖)
    (hv : ‖y-x₀‖ ≤ M*‖w‖*‖v‖) :
    2*launchRemainder H x x₁ x₀ y ≤ stageError K M H*‖w‖^2*‖v‖ := by
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) hH) hy (norm_nonneg _) (by positivity)
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hz hH) hy (norm_nonneg _) (by positivity)
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left hw hH) hv (norm_nonneg _) (by positivity)
  unfold stageError launchRemainder
  linarith only [ha,hb,hc]

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem shifted_inside (ht : t ∈ Icc τ T) (hx : |A t|+‖x-scalarLift A t‖ < p.d) :
    ‖x.fst‖ < p.d ∧ ‖x.snd‖ < p.d ∧ cutPoint p e t (scalarLift A t) = homPair p e A t := by
  unfold scalarLift at hx
  have ha := g.band _ ht
  have hf := WithLp.norm_fst_le _ (x-scalarLift A t)
  have hs := WithLp.norm_snd_le _ (x-scalarLift A t)
  rw [fast_sub,scalarLift,pt_fst] at hf
  rw [slow_sub,scalarLift,pt_snd,sub_zero] at hs
  have hi := norm_le_norm_sub_add x.fst (flat (A t))
  rw [norm_flat] at hi
  refine ⟨by linarith only [hi,hf,hx],by linarith only [hs,hx,abs_nonneg (A t)],?_⟩
  have hu : ‖flat (A t)‖ ≤ p.d := by rw [norm_flat]; exact ha.le
  rw [cutPoint,scalarLift,pt_fst,pt_snd,cut_inside p g.cutoff g.scale hu,
    cut_inside p g.cutoff g.scale (by rw [norm_zero]; exact g.scale.le),add_zero]
  rfl

variable (d₀ : CubicForces p l K b C M D₀ H) (h : RootStability p δ N)
include d₀ h

theorem stage_bound (hw : ‖w‖ < 2*p.r) (ht : t ∈ Icc τ T)
    (ha : |A t|+freeCost p l b C e*‖w‖ < p.d) (v : W) :
    let y := freeColumn p n e τ (A τ) k w v t
    ‖rhsJac p n e t (bare p n e τ (A τ) k w t) (0,y) -
      rhsJac p n e t (scalarLift A t) (0,y) - pairDrive p n e τ A k w v t‖ ≤
      stageError (freeCost p l b C e) (freeBend p l b C M N e) H * ‖w‖^2 * ‖v‖ := by
  intro y
  let x := bare p n e τ (A τ) k w t
  have hs := g.span ht
  have hd := h.free_value g.toForceJets g.toLaunchTime g.data (A τ) hw g.zero_ball hs
  have hr := h.free_remainder g.toForceJets g.toLaunchTime g.data (A τ) hw hs
  have hu := h.free_change g.toForceJets g.toLaunchTime g.data (A τ) hw g.zero_ball v hs
  rw [g.centered ht,sub_zero] at hd
  rw [g.centered ht] at hr
  rw [sub_zero] at hu
  obtain ⟨hx,hz,he⟩ := g.shifted_inside (x := x) ht
    (lt_of_le_of_lt (add_le_add_right hd _) ha)
  obtain ⟨hx₀,hz₀,_⟩ := g.shifted_inside (x := scalarLift A t) ht
    (by rw [sub_self,norm_zero,add_zero]; exact g.band _ ht)
  have hd' := d₀.load_error g.small g.one (g.range hs) hx₀ hz₀ hx hz n
    (pureColumn p n e τ A k w t) (pureColumn p n e τ A k v t) y
  rw [he] at hd'
  exact hd'.trans (combine_remainders (h.free_pos _ _ _ _).le (h.bend_nn g.toForceJets g.toLaunchTime)
    d₀.big.le hd hr (h.free_norm g.toForceJets g.toLaunchTime g.data _ hw v hs)
      (h.free_norm g.toForceJets g.toLaunchTime g.data _ g.zero_ball w hs) hu)

end WaveLaunch

end FoldManifolds
