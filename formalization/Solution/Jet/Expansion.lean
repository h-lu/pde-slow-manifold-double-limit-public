module
public import Solution.Jet.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second variation of the launched tangent map with a uniform Taylor bound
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

def columnTaylor (p : Data) (l : ℕ) (b C M N H e : ℝ) := flowCost p l b C e *
  (seedError p N H + stepLength p e * stageError (freeCost p l b C e) (freeBend p l b C M N e) H)

theorem WaveWindow.residual (g : WaveWindow p l K b C M e τ T A)
    (hv : Evolution p pde e τ T V F)
    (hr : 0 ≤ R) (hF : ∀ t ∈ Icc τ T,
       ‖F t - rhsJac p n e t (scalarLift A t) (0,V t)‖ ≤ R) (ht : t ∈ Icc τ T) :
    ‖V t‖ ≤ flowCost p l b C e * (‖V τ‖ + stepLength p e*R) := by
  refine (hv.stability g.small.1.le g.lip_nonneg hr (fun r h₁ => ?_) ht).trans
    (mul_le_mul (g.toLaunchTime.cost g.toForceJets (g.span ht)) (add_le_add_right
      (mul_le_mul_of_nonneg_right (sub_le_sub g.endTime.2 g.start.1) hr) _)
      (add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr g.endTime.1) hr))
        (flowCost_pos _ _ _ _ _).le)
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (hF r h₁) (g.lipschitz_field g.small (g.range (g.span h₁)) n _ _))

theorem forcing_cancel (B₀ : ℝ × E →L[ℝ] E) (x y v z w : E) :
    x-B₀ (0,y)-(B₀ (0,z)+w)-B₀ (0,v-y-z) = x-B₀ (0,v)-w := by
  rw [show ((0:ℝ),v-y-z) = ((0:ℝ),v)-(0,y)-(0,z) by
    rw [Prod.mk_sub_mk,Prod.mk_sub_mk,sub_zero,sub_zero],map_sub,map_sub]
  abel

theorem launch_difference {P Q : ℝ → ℝ × E →L[ℝ] E}
    (hQ : Evolution p pde e τ T V' (fun t => Q t (0,V' t)))
    (hP : Evolution p pde e τ T V (fun t => P t (0,V t)))
    (hY : Evolution p pde e τ T Y (fun t => P t (0,Y t)+G t)) :
    Evolution p pde e τ T (V'-V-Y) (fun t =>
      Q t (0,V' t)-P t (0,V t)-(P t (0,Y t)+G t)) :=
  (hQ.difference hP).difference hY

theorem WaveWindow.combine (g : WaveWindow p l K b C M e τ T A)
    (hQ : Pulse p n e τ F 0 V') (hP : Pulse p n e τ Z 0 V)
    (hY : Evolution p pde e τ T Y (fun t => rhsJac p n e t (scalarLift A t) (0,Y t)+G t))
    (hc : EqOn Z (scalarLift A) (Icc τ T)) (hr : 0 ≤ R)
    (hb : ∀ t ∈ Icc τ T, ‖rhsJac p n e t (F t) (0,V' t) -
      rhsJac p n e t (scalarLift A t) (0,V' t) - G t‖ ≤ R) (ht : t ∈ Icc τ T) :
    ‖V' t-V t-Y t‖ ≤ flowCost p l b C e *
      (‖V' τ-V τ-Y τ‖+stepLength p e*R) := by
  have hP' : Evolution p pde e τ T V (fun t => rhsJac p n e t (scalarLift A t) (0,V t)) :=
    (Evolution.restrict hP le_rfl g.endTime.1 g.endTime.2).change_source
      (fun s hs => by dsimp only; rw [hc hs])
  have hd := launch_difference (P := fun t => rhsJac p n e t (scalarLift A t))
    (Q := fun t => rhsJac p n e t (F t))
    (Evolution.restrict hQ le_rfl g.endTime.1 g.endTime.2) hP' hY
  have hi := g.residual (n := n) (t := t) hd hr
  simp only [Pi.sub_apply,forcing_cancel] at hi
  exact hi hb ht

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

variable (d₀ : CubicForces p l K b C M D₀ H) (h : RootStability p δ N)
include d₀ h

theorem expansion_start (hw : ‖w‖ < 2*p.r) (hr : (rootLip p+1)*‖w‖ ≤ p.d)
    (hy : MixedPulse p n e τ T A k w v Y) :
    ‖freeColumn p n e τ (A τ) k w v τ - pureColumn p n e τ A k v τ-Y τ‖ ≤
      seedError p N H*‖w‖^2*‖v‖ := by
  change ‖_-freeColumn p n e τ (A τ) k 0 v τ-Y τ‖ ≤ _
  rw [RootStability.free_start g.toForceJets g.toLaunchTime g.data _ hw,
    RootStability.free_start g.toForceJets g.toLaunchTime g.data _ g.zero_ball,
    pairLift_derivative g.data hw,pairLift_derivative g.data g.zero_ball,hy.seed,pairStart,
    pt_sub,sub_self,pt_sub,sub_zero,pt_fast_norm]
  exact h.seed_expansion g.data d₀ hw hr v

theorem response_error (hw : ‖w‖ < 2*p.r)
    (ha : ∀ t ∈ Icc τ T, |A t|+freeCost p l b C e*‖w‖ < p.d)
    (hy : MixedPulse p n e τ T A k w v Y) (ht : t ∈ Icc τ T) :
    ‖freeColumn p n e τ (A τ) k w v t-pureColumn p n e τ A k v t-Y t‖ ≤
      flowCost p l b C e * (‖freeColumn p n e τ (A τ) k w v τ-pureColumn p n e τ A k v τ-Y τ‖+
        stepLength p e*(stageError (freeCost p l b C e) (freeBend p l b C M N e) H * ‖w‖^2 * ‖v‖)) := by
  let Q := freeColumn p n e τ (A τ) k w v
  let P := pureColumn p n e τ A k v
  have hQ : Pulse p n e τ (bare p n e τ (A τ) k w) 0 Q :=
    g.toLaunchTime.columns g.toForceJets g.data _ hw _
  have hP : Pulse p n e τ (bare p n e τ (A τ) k 0) 0 P := g.pulse v
  have hf := h.free_pos l b C e
  have hb := h.bend_nn g.toForceJets g.toLaunchTime
  have hh := d₀.big
  exact g.toWaveWindow.combine (G := pairDrive p n e τ A k w v) hQ hP hy.evolution g.centered
    (R := stageError (freeCost p l b C e) (freeBend p l b C M N e) H * ‖w‖^2 * ‖v‖)
    (by unfold stageError; positivity) (fun s hs => g.stage_bound d₀ h hw hs (ha _ hs) v) ht

theorem column_expansion (hw : ‖w‖ < 2*p.r) (hr : (rootLip p+1)*‖w‖ ≤ p.d)
    (ha : ∀ t ∈ Icc τ T, |A t|+freeCost p l b C e*‖w‖ < p.d)
    (hy : MixedPulse p n e τ T A k w v Y) (ht : t ∈ Icc τ T) :
    ‖freeColumn p n e τ (A τ) k w v t-pureColumn p n e τ A k v t-Y t‖ ≤
      columnTaylor p l b C M N H e * ‖w‖^2 * ‖v‖ :=
  (g.response_error d₀ h hw ha hy ht).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_left (g.expansion_start d₀ h hw hr hy) _)
      (flowCost_pos _ _ _ _ _).le).trans_eq (by unfold columnTaylor; ring))

end WaveLaunch
namespace WavePair
variable (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
include g

theorem expansion (ha : 0 ≤ a) (hw : a < 2*p.r) (hr : (rootLip p+1)*a ≤ p.d)
    (hs : ∀ t ∈ Icc τ T, |A t| + freeCost p l b C e*a < p.d) (ht : t ∈ Icc τ T) :
    ‖freeColumn p n e τ (A τ) k (a • modeLabel i) (modeLabel j) t-
      pureColumn p n e τ A k (modeLabel j) t-a • Y t‖ ≤ columnTaylor p l b C M N H e*a^2 := by
  have hi : ‖a • modeLabel i‖ = a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,modeLabel_norm,mul_one]
  have hh := g.column_expansion g.cubic g.stable (w := a • modeLabel i)
    (hi.trans_lt hw) (by rwa [hi]) (fun t ht => by rw [hi]; exact hs t ht)
    (g.mixed.smul g.domain.sections a) ht
  rwa [hi,modeLabel_norm,mul_one,Pi.smul_apply] at hh

end WavePair

end FoldManifolds
