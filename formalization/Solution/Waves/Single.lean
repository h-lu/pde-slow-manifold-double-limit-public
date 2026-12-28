module
public import Solution.Waves.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact two-dimensional mode plane of a homogeneous label column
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

def singlePair (j : ℕ) (a b : ℝ) : E := pt (a • axis j) (b • axis j)

@[simp] theorem singlePair_fst (j : ℕ) (a b : ℝ) :
    (singlePair j a b).fst j = a := by simp [singlePair]

@[simp] theorem singlePair_snd (j : ℕ) (a b : ℝ) :
    (singlePair j a b).snd j = b := by simp [singlePair]

theorem singlePair_zero (hi : i ≠ j) (a b : ℝ) :
    (singlePair j a b).fst i = 0 ∧ (singlePair j a b).snd i = 0 := by simp [singlePair,hi]

theorem singlePair_bound (j : ℕ) (a b : ℝ) : ‖singlePair j a b‖ ≤ |a|+|b| := by
  refine (norm_pt_le _ _).trans ?_
  simp only [norm_smul,norm_axis,Real.norm_eq_abs,mul_one,le_refl]

theorem singlePair_eq (h : ∀ i, i ≠ j → x.fst i = 0 ∧ x.snd i = 0) :
    x = singlePair j (x.fst j) (x.snd j) := by
  apply pt_ext <;> apply eq_of_coords <;> intro i
  · obtain rfl|hh := eq_or_ne i j
    · exact (singlePair_fst _ _ _).symm
    exact (h _ hh).1.trans (singlePair_zero hh _ _).1.symm
  obtain rfl|hh := eq_or_ne i j
  · exact (singlePair_snd _ _ _).symm
  exact (h _ hh).2.trans (singlePair_zero hh _ _).2.symm

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem mean_fast (v : W) (ht : t ∈ Icc τ T) :
    (pureColumn p n e τ A k v t).fst 0 = 0 := by
  let f := fun s => (pureColumn p n e τ A k v s).fst 0
  have hf : ContinuousOn f (Icc τ T) :=
    (fastRow 0).continuous.comp_continuousOn ((g.pulse v).cont.mono g.span)
  have h₀ : f τ = 0 := by rw [show f τ = _ from (g.seeds v 0).1,ext_zero_apply,mul_zero]
  have h := gronwall_of_deriv (x := fun s => f s*f s) (k := 2*C) (hf.mul hf) (t := t)
    (fun s hs => by
      have hu := Ioo_subset_Icc_self hs
      have hv := g.range (g.span hu)
      have hh := (Evolution.ode (g.pulse v) (Ioo_subset_Ioo_right g.endTime.2 hs) 0).1
      dsimp only at hh
      have hk : keeps n 0 := by unfold keeps pde; omega
      rw [g.rhs_apply g.small hv,pt_fst,P_apply,ite_eq_left hk,g.centered hu,
        g.jac_scalar g.extra.scalar.1 g.small hv (g.band _ hu),
        g.mean_slow v hu,μ_zero,neg_zero,zero_mul,zero_add,mul_zero,add_zero] at hh
      change HasDerivAt f ((waveMatrix p A e).a s*f s) s at hh
      refine ⟨_,?_,hh.mul hh⟩
      linarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (g.cap.bound s hu).1)
        (sq_nonneg (f s))]) ht
  rw [h₀,mul_zero,mul_zero] at h
  change f t = 0
  nlinarith

theorem single (hj : 0 < j) (ht : t ∈ Icc τ T) :
    pureColumn p n e τ A k (modeLabel j) t =
      singlePair j (waveFast p n e τ A k j t) (waveSlow p n e τ A k j t) := by
  apply singlePair_eq
  intro i hi
  by_cases hk : keeps n i
  · rcases i.eq_zero_or_pos with rfl|hi'
    · exact ⟨g.mean_fast _ ht,g.mean_slow _ ht⟩
    have hr := g.frequency (modeLabel j) hi' hk ht
    rwa [modeLabel_ext hj,axis_apply,ite_eq_right hi,zero_mul,zero_mul] at hr
  exact g.outside _ hk ht

theorem single_bound (hj : 0 < j) (hk : keeps n j) (ht : t ∈ Icc τ T) :
    ‖pureColumn p n e τ A k (modeLabel j) t‖ ≤
      (waveTilt p C 1+1)*Real.exp (4*p.b*waveDrag p C)*attenuation e (μ p j) (t-τ) := by
  have hi := g.harmonic hj hk
  rw [g.single hj ht]
  refine (singlePair_bound _ _ _).trans ?_
  rw [abs_of_pos (hi.pos ht),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi.uniform ht (g.age ht)).2
    (add_nonneg (g.tilt Nat.one_pos).le zero_le_one))
  rw [add_mul,one_mul]
  exact add_le_add_left ((hi.ratio ht).trans
    (mul_le_mul_of_nonneg_right (g.tilt_le hj) (hi.pos ht).le)) _

theorem same {k' : Critical} (g' : WaveLaunch p m l K b C M e τ T δ A k')
    (hj : 0 < j) (hk : keeps n j) (hk' : keeps m j) (ht : t ∈ Icc τ T) :
    waveFast p n e τ A k j t = waveFast p m e τ A k' j t ∧
      waveSlow p n e τ A k j t = waveSlow p m e τ A k' j t := by
  simpa only [one_mul] using (g.harmonic hj hk).toWaveEq.multiple
    (g'.harmonic hj hk').toWaveEq g.cap ⟨g.small.1.le,g.one⟩ (μ_nonneg p j)
    (a := 1) (by rw [(g.start_wave hj hk).1,(g'.start_wave hj hk').1,one_mul])
    (by rw [(g.start_wave hj hk).2,(g'.start_wave hj hk').2,one_mul]) ht

end WaveLaunch

end FoldManifolds

