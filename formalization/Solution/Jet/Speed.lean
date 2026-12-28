module
public import Solution.Jet.Expansion
public import Solution.Launch.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time derivatives from data with finitely many slow frequencies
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


def launchSpeed (p : Data) (n m : ℕ) (e τ a : ℝ) (k : Critical) (w : W) :=
  cutForce p n e τ (plainSeed p n a k w) - pt (baseFlux p n k w) (e • finiteFlux p m (clip n w))

theorem limited_compatible (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (hm : 0 < m)
    (hc : clip m w = w) (e τ a : ℝ) :
    Compatible p e (plainSeed p n a k w) (cutForce p n e τ (plainSeed p n a k w))
      (launchSpeed p n m e τ a k w) := by
  intro j
  have h₀ : μ p j * flat (a-ub p) j = 0 := by
    by_cases hj : j = 0
    · rw [hj,μ_zero,zero_mul]
    rw [flat_apply,ite_eq_right hj,mul_zero]
  constructor
  · change (cutForce p n e τ (plainSeed p n a k w)).fst j - baseFlux p n k w j =
      -(μ p j)*(baseLift p n k w j + flat (a-ub p) j) + _
    rw [neg_mul,mul_add,hg.flux hw,h₀,add_zero]
    ring
  · rw [launchSpeed,slow_sub,lp.coeFn_sub,Pi.sub_apply,pt_snd,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,finiteFlux_apply p hm,clip_comm,hc]
    change _ = -(e*μ p j)*ext (clip n w) j + _
    ring

theorem finiteFlux_norm (p : Data) (m : ℕ) (w : W) : ‖finiteFlux p m w‖ ≤ μ p m*‖w‖ :=
  (diagonal_norm_le (truncateRate p m) (ext (clip m w))).trans
    (mul_le_mul_of_nonneg_left ((norm_ext _).trans_le (norm_clip_le _ _)) (μ_nonneg _ _))

def freeSpeedCost (p : Data) (l : ℕ) (b C e : ℝ) :=
  flowCost p l b C e * (forceBound p l b C + 1 + stepLength p e*timeLip p l b C)
def speedBend (p : Data) (l m : ℕ) (b C M e : ℝ) :=
  flowCost p l b C e * (forceLip p l b C*(rootLip p+1) + (rootFluxLip p+μ p m)+
    stepLength p e * (2*jacLip p l b C M * freeCost p l b C e * (1+freeSpeedCost p l b C e)))

namespace LaunchTime
variable (d₀ : LaunchTime p e τ) (g : ForceJets p l K b C M)
  (hg : EntranceData p n k)
include d₀ g hg

theorem limited (hw : ‖w‖ < 2*p.r) (hm : 0 < m) (hc : clip m w = w) (a : ℝ) :
    ∃ V, Pulse p n e τ (bare p n e τ a k w) 1 V ∧
      V τ = launchSpeed p n m e τ a k w ∧ TimeCurve τ (last p e) (bare p n e τ a k w) V := by
  obtain ⟨hy,hy'⟩ := d₀.solution g hg a hw
  obtain ⟨V,hv,hi⟩ := d₀.pulse g hy'.continuous n 1 (launchSpeed p n m e τ a k w)
  refine ⟨V,hv,hi,d₀.velocity g hy' hv ?_⟩
  rw [hi,evalForce,hy]
  exact limited_compatible hg hw hm hc e τ a

theorem uniform_speed (h : RootDomain p δ)
    (hv : Pulse p n e τ (bare p n e τ a k 0) 1 V)
    (hi : V τ = launchSpeed p n m e τ a k 0) (ht : t ∈ launchSpan p e τ) :
    ‖V t‖ ≤ freeSpeedCost p l b C e := by
  have hz : ‖(0:W)‖ < 2*p.r := by rw [norm_zero]; linarith [h.radius]
  have h₀ : ‖V τ‖ ≤ forceBound p l b C+1 := by
    rw [hi,launchSpeed,clip_zero,map_zero,smul_zero]
    exact (norm_sub_le _ _).trans (add_le_add
      (g.norm d₀.small (d₀.range (left_mem_Icc.mpr d₀.length.le)) _ _)
        ((pt_fast_norm _).trans_le (h.flux_bound hg hz)))
  refine (Evolution.stability hv d₀.small.1.le g.lip_nonneg (timeLip_nn _ _ _ _)
    (fun _ hr => g.time_jac d₀.small d₀.one (d₀.range hr) n _ _) ht).trans ?_
  exact mul_le_mul (d₀.cost g ht) (add_le_add h₀ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left d₀.start.1 _) (timeLip_nn _ _ _ _))) (add_nonneg (norm_nonneg _)
      (mul_nonneg (sub_nonneg.mpr d₀.length.le) (timeLip_nn _ _ _ _))) (flowCost_pos _ _ _ _ _).le

end LaunchTime

end FoldManifolds

