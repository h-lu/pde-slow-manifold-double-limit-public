module
public import Solution.Jet.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Velocity comparison with the homogeneous trajectory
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


def freeTime (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w : W) (t : ℝ) :=
  deriv (bare p n e τ a k w) t
def freeVelocity (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w : W) (t : ℝ) :=
  freeTime p n e τ a k w t + pt 0 (flat (-e))
def homVelocity (p : Data) (e : ℝ) (A : ℝ → ℝ) (t : ℝ) :=
  singlePair 0 (p.R.f (rowPoint p A e t)) (-e)

namespace RootStability
variable (h : RootStability p δ N) (g : ForceJets p l K b C M)
  (d₀ : LaunchTime p e τ) (hg : EntranceData p n k)
include h g d₀ hg

theorem speed_change (a : ℝ) (hw : ‖w‖ < 2*p.r) (m : ℕ) :
    ‖launchSpeed p n m e τ a k w-launchSpeed p n m e τ a k 0‖ ≤
      (forceLip p l b C*(rootLip p+1)+(rootFluxLip p+μ p m))*‖w‖ := by
  have hf := h.flux_lip hg hw h.null_ball (show p.h ∈ Icc (-p.h) p.h from
    ⟨by linarith [h.order],le_rfl⟩)
  rw [lower_self,lower_self,sub_zero,norm_ext] at hf
  have hs : ‖e • finiteFlux p m (clip n w)‖ ≤ μ p m*‖w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos d₀.small.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) d₀.one).trans ((finiteFlux_norm p m _).trans
      (mul_le_mul_of_nonneg_left (norm_clip_le _ _) (μ_nonneg _ _)))
  rw [launchSpeed,launchSpeed,sub_sub_sub_comm,clip_zero,map_zero,smul_zero,pt_sub,sub_zero,
    add_mul,add_mul,mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add
    ((g.strong d₀.small (d₀.range (left_mem_Icc.mpr d₀.length.le)) n _ _).trans ?_)
      ((norm_pt_le _ _).trans (add_le_add hf hs)))
  rw [plainSeed_diff,pairLift_zero hg]
  exact mul_le_mul_of_nonneg_left (h.pair_ball hg hw) g.lip_nonneg

theorem time_change (a : ℝ) (hw : ‖w‖ < 2*p.r) (hm : 0 < m) (hc : clip m w = w)
    (ht : t ∈ Ioo τ (last p e)) :
    ‖freeTime p n e τ a k w t-freeTime p n e τ a k 0 t‖ ≤
      speedBend p l m b C M e * ‖w‖ := by
  obtain ⟨V,hv,hv₀,hv'⟩ := d₀.limited g hg hw hm hc a
  obtain ⟨U,hu,hu₀,hu'⟩ := d₀.limited g hg h.null_ball hm (clip_zero _) a
  obtain ⟨hy,hy'⟩ := d₀.solution g hg a hw
  obtain ⟨hz,hz'⟩ := d₀.solution g hg a h.null_ball
  rw [freeTime,freeTime,(hv'.derive t ht).deriv,(hu'.derive t ht).deriv]
  have ht' := Ioo_subset_Icc_self ht
  refine (d₀.column_change g hy' hz' hv hu
    (fun _ hs => d₀.uniform_speed g hg h.toRootDomain hu hu₀ hs) ht').trans ?_
  rw [hv₀,hu₀,hy,hz,plainSeed_diff,pairLift_zero hg,abs_one]
  have hf := flowCost_pos p l b C e
  have hi := mul_le_mul_of_nonneg_left (h.pair_ball hg hw) hf.le
  have hj := g.jacLip_nn
  have hs := (norm_nonneg _).trans (d₀.uniform_speed g hg h.toRootDomain hu hu₀ ht')
  exact (mul_le_mul_of_nonneg_left (add_le_add (h.speed_change g d₀ hg a hw m)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity))
        (g.stepLength_pos d₀.small).le)) hf.le).trans_eq
    (by unfold speedBend freeCost; ring)

end RootStability

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem centered_time (ht : t ∈ Ioo τ T) :
    freeTime p n e τ (A τ) k 0 t = pt (flat (p.R.f (rowPoint p A e t))) 0 := by
  have he (s : ℝ) : (ptFast ∘L flatLI.toContinuousLinearMap) (A s) = scalarLift A s := rfl
  have hd := (ptFast ∘L flatLI.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
    (g.scalar t (Ioo_subset_Icc_self ht))
  refine HasDerivAt.deriv (hd.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (g.centered (Ioo_subset_Icc_self hs)).trans
    (he s).symm

theorem time_shift (h : RootStability p δ N) (hw : ‖w‖ < 2*p.r)
    (hm : 0 < m) (hc : clip m w = w) (ht : t ∈ Ioo τ T) :
    ‖freeVelocity p n e τ (A τ) k w t-homVelocity p e A t‖ ≤
      speedBend p l m b C M e * ‖w‖ := by
  have hh : homVelocity p e A t = freeTime p n e τ (A τ) k 0 t + pt 0 (flat (-e)) := by
    rw [g.centered_time ht,homVelocity,singlePair]
    have ha (a : ℝ) : a • axis 0 = flat a := by
      refine eq_of_coords (fun j => ?_)
      by_cases hj : j = 0 <;> simp [hj,flat_apply]
    rw [ha,ha]
    apply pt_ext <;> simp
  rw [hh,freeVelocity,add_sub_add_right_eq_sub]
  exact h.time_change g.toForceJets g.toLaunchTime g.data _ hw hm hc
    (Ioo_subset_Ioo_right g.endTime.2 ht)

end WaveLaunch

end FoldManifolds
