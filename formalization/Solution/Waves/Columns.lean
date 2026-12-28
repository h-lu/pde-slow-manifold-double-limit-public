module
public import Solution.Waves.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The homogeneous Fourier response to an arbitrary starting label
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

structure WaveLaunch (p : Data) (n l : ℕ) (K b C M e τ T δ : ℝ) (A : ℝ → ℝ) (k : Critical) : Prop
    extends WaveWindow p l K b C M e τ T A where
  domain : RootDomain p δ
  data : EntranceData p n k

def pureColumn (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (v : W) : Path :=
  fun t => labelDiff (bare p n e τ (A τ) k) t 0 v

def waveFast (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (j : ℕ) (t : ℝ) :=
  (pureColumn p n e τ A k (modeLabel j) t).fst j

def waveSlow (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (j : ℕ) (t : ℝ) :=
  (pureColumn p n e τ A k (modeLabel j) t).snd j

theorem Heat.zero_load (h : Heat L τ T φ ψ) (ht : t ∈ Icc τ T) (h₀ : φ τ = 0)
    (hf : ∀ s ∈ Icc τ t, ψ s = 0) : φ t = 0 := by
  rw [h t ht,h₀,mul_zero,zero_add]
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
  rw [uIcc_of_le ht.1]
  intro s hs
  dsimp only
  rw [hf s hs,mul_zero]

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem centered : EqOn (bare p n e τ (A τ) k 0) (scalarLift A) (Icc τ T) :=
  g.toLaunchTime.flat g.toForceJets g.data g.domain.radius g.scalar g.endTime
    fun _ ht => (g.band _ ht).le

theorem zero_ball : ‖(0:W)‖ < 2*p.r := by rw [norm_zero]; linarith [g.domain.radius]

theorem pulse (v : W) :
    Pulse p n e τ (bare p n e τ (A τ) k 0) 0 (pureColumn p n e τ A k v) :=
  g.toLaunchTime.columns g.toForceJets g.data (A τ) g.zero_ball v

theorem seeds (v : W) (j : ℕ) :
    (pureColumn p n e τ A k v τ).fst j = rootSlope p j * ext (clip n v) j ∧
    (pureColumn p n e τ A k v τ).snd j = ext (clip n v) j := by
  rw [pureColumn,labelDiff,(g.toLaunchTime.initial g.toForceJets g.data _ g.zero_ball).fderiv]
  exact g.domain.seed_column g.data _ _ _

theorem ordinary (v : W) (hj : 0 < j) (hk : keeps n j) :
    WaveEq (waveMatrix p A e) e (μ p j) τ T (fun t => (pureColumn p n e τ A k v t).fst j)
      (fun t => (pureColumn p n e τ A k v t).snd j) :=
  (g.pulse v).wave g.toForceJets g.toLaunchTime g.endTime.2 g.centered g.band hj hk

theorem start_wave (hj : 0 < j) (hk : keeps n j) :
    waveFast p n e τ A k j τ = rootSlope p j ∧ waveSlow p n e τ A k j τ = 1 := by
  simpa only [modeLabel_keep hj hk,modeLabel_ext hj,axis_apply,↓reduceIte,mul_one]
    using! g.seeds (modeLabel j) j

theorem harmonic (hj : 0 < j) (hk : keeps n j) :
    WaveLine (waveMatrix p A e) e (μ p j) τ T C (waveTilt p C j) (waveDrag p C)
      (waveFast p n e τ A k j) (waveSlow p n e τ A k j) :=
  g.line g.domain.sections hj (g.ordinary _ hj hk) (g.start_wave hj hk).1 (g.start_wave hj hk).2

theorem frequency (v : W) (hj : 0 < j) (hk : keeps n j) (ht : t ∈ Icc τ T) :
    (pureColumn p n e τ A k v t).fst j = ext v j * waveFast p n e τ A k j t ∧
    (pureColumn p n e τ A k v t).snd j = ext v j * waveSlow p n e τ A k j t := by
  obtain ⟨ha,hb⟩ := g.seeds v j
  rw [ext_clip,P_apply,ite_eq_left hk] at ha hb
  exact (g.ordinary v hj hk).multiple (g.harmonic hj hk).toWaveEq g.cap
    ⟨g.small.1.le,g.one⟩ (μ_nonneg p j)
    (by rw [ha,(g.start_wave hj hk).1,mul_comm]) (by rw [hb,(g.start_wave hj hk).2,mul_one]) ht

theorem outside (v : W) (hk : ¬keeps n j) (ht : t ∈ Icc τ T) :
    (pureColumn p n e τ A k v t).fst j = 0 ∧ (pureColumn p n e τ A k v t).snd j = 0 := by
  obtain ⟨ha,hb⟩ := g.seeds v j
  rw [ext_clip,P_apply,ite_eq_right hk] at ha hb
  obtain ⟨hf,hs⟩ := (g.pulse v).2.2.2.2 j
  refine ⟨hf.zero_load (g.span ht) (ha.trans (mul_zero _)) ?_,
    hs.zero_load (g.span ht) hb ?_⟩
  · intro s hs
    dsimp only
    rw [g.rhs_apply g.small (g.range (Icc_subset_Icc_right (g.span ht).2 hs)),pt_fst,P_apply,
      ite_eq_right hk]
  intro s hs
  dsimp only
  rw [g.rhs_apply g.small (g.range (Icc_subset_Icc_right (g.span ht).2 hs)),pt_snd,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,Q_apply,P_apply,ite_eq_right hk,ite_self,mul_zero]

theorem mean_slow (v : W) (ht : t ∈ Icc τ T) :
    (pureColumn p n e τ A k v t).snd 0 = 0 := by
  refine ((g.pulse v).2.2.2.2 0).2.zero_load (g.span ht)
    ((g.seeds v 0).2.trans (ext_zero_apply _)) ?_
  intro s hs
  dsimp only
  rw [g.rhs_apply g.small (g.range (Icc_subset_Icc_right (g.span ht).2 hs)),pt_snd,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Q_apply,ite_eq_left rfl,mul_zero]
end WaveLaunch

end FoldManifolds
