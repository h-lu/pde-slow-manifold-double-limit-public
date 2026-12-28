module
public import Solution.Pairs.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz and first variation estimates for uncorrected launches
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

def freeCost (p : Data) (l : ℕ) (b C e : ℝ) :=
  flowCost p l b C e*(rootLip p+1)
def freeBend (p : Data) (l : ℕ) (b C M N e : ℝ) :=
  flowCost p l b C e*(seedBend p N+stepLength p e*(2*jacLip p l b C M*freeCost p l b C e^2))

def freeColumn (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w v : W) : Path :=
  fun t => labelDiff (bare p n e τ a k) t w v

namespace RootStability
variable (h : RootStability p δ N) (g : ForceJets p l K b C M)
  (d₀ : LaunchTime p e τ) (hg : EntranceData p n k)
include h g d₀ hg

omit g d₀ hg in
theorem free_pos (l : ℕ) (b C e : ℝ) : 0 < freeCost p l b C e :=
  mul_pos (flowCost_pos _ _ _ _ _) (by linarith [h.lip])

omit hg in
theorem bend_nn : 0 ≤ freeBend p l b C M N e := by
  have := h.bend
  have := g.stepLength_pos d₀.small
  have := g.jacLip_nn
  have := flowCost_pos p l b C e
  unfold freeBend; positivity

omit h in
theorem free_start (a : ℝ) (hw : ‖w‖ < 2*p.r) (v : W) :
    freeColumn p n e τ a k w v τ = fderiv ℝ (pairLift p n k) w v := by
  rw [freeColumn,labelDiff,(d₀.initial g hg a hw).fderiv,plainSeed_pair hg a hw]

theorem free_value (a : ℝ) (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r)
    (ht : t ∈ launchSpan p e τ) :
    ‖bare p n e τ a k w t-bare p n e τ a k v t‖ ≤ freeCost p l b C e*‖w-v‖ := by
  obtain ⟨hy,hy'⟩ := d₀.solution g hg a hw
  obtain ⟨hz,hz'⟩ := d₀.solution g hg a hv
  refine (d₀.depend g hy' hz' ht).trans ?_
  rw [hy,hz,plainSeed_diff,freeCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.pair_lip hg hw hv) (flowCost_pos _ _ _ _ _).le

theorem free_norm (a : ℝ) (hw : ‖w‖ < 2*p.r) (v : W) (ht : t ∈ launchSpan p e τ) :
    ‖freeColumn p n e τ a k w v t‖ ≤ freeCost p l b C e*‖v‖ := by
  have hv : Pulse p n e τ (bare p n e τ a k w) 0 (freeColumn p n e τ a k w v) :=
    d₀.columns g hg a hw v
  refine (d₀.uniform g hv ht).trans ?_
  rw [free_start g d₀ hg a hw,freeCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.pair_norm hg hw v) (flowCost_pos _ _ _ _ _).le

theorem free_remainder (a : ℝ) (hw : ‖w‖ < 2*p.r) (ht : t ∈ launchSpan p e τ) :
    ‖bare p n e τ a k w t-bare p n e τ a k 0 t-freeColumn p n e τ a k 0 w t‖ ≤
      freeBend p l b C M N e*‖w‖^2 := by
  obtain ⟨hy,hy'⟩ := d₀.solution g hg a hw
  obtain ⟨hz,hz'⟩ := d₀.solution g hg a h.null_ball
  have hv : Pulse p n e τ (bare p n e τ a k 0) 0 (freeColumn p n e τ a k 0 w) :=
    d₀.columns g hg a h.null_ball w
  refine (d₀.remainder g hz' hy' hv ht).trans ?_
  rw [hy,hz,plainSeed_diff,pairLift_zero hg,free_start g d₀ hg a h.null_ball]
  have hl := flowCost_pos p l b C e
  have hc := g.jacLip_nn
  have hi := mul_le_mul_of_nonneg_left (h.pair_ball hg hw) hl.le
  rw [← mul_assoc] at hi
  exact (mul_le_mul_of_nonneg_left (add_le_add (h.pair_remainder hg hw)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hi 2) (by positivity))
      (g.stepLength_pos d₀.small).le)) hl.le).trans_eq (by unfold freeBend freeCost; ring)

theorem free_change (a : ℝ) (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r) (w₀ : W)
    (ht : t ∈ launchSpan p e τ) :
    ‖freeColumn p n e τ a k w w₀ t-freeColumn p n e τ a k v w₀ t‖ ≤
      freeBend p l b C M N e*‖w-v‖*‖w₀‖ := by
  obtain ⟨hy,hy'⟩ := d₀.solution g hg a hw
  obtain ⟨hz,hz'⟩ := d₀.solution g hg a hv
  have h₀ : Pulse p n e τ (bare p n e τ a k w) 0 (freeColumn p n e τ a k w w₀) :=
    d₀.columns g hg a hw w₀
  have h₁ : Pulse p n e τ (bare p n e τ a k v) 0 (freeColumn p n e τ a k v w₀) :=
    d₀.columns g hg a hv w₀
  refine (d₀.column_change g hy' hz' h₀ h₁ (fun _ hs => h.free_norm g d₀ hg a hv w₀ hs) ht).trans ?_
  rw [hy,hz,plainSeed_diff,free_start g d₀ hg a hw,free_start g d₀ hg a hv,abs_zero,zero_add]
  have hi := (fderiv ℝ (pairLift p n k) w-fderiv ℝ (pairLift p n k) v).le_of_opNorm_le
    (h.pair_change hg hw hv) w₀
  rw [sub_apply] at hi
  have hl := flowCost_pos p l b C e
  have hh := h.free_pos l b C e
  have hc := g.jacLip_nn
  have hs := mul_le_mul_of_nonneg_left (h.pair_lip hg hw hv) hl.le
  exact (mul_le_mul_of_nonneg_left (add_le_add hi (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
      (by positivity)) (g.stepLength_pos d₀.small).le)) hl.le).trans_eq
        (by unfold freeBend freeCost; ring)

end RootStability

end FoldManifolds

