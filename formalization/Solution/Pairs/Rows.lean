module
public import Solution.Pairs.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact forced rows of the mixed pulse, including the missing slow mean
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

def WaveMatrix.row (W₀ : WaveMatrix) (m : ℕ) : WaveMatrix :=
  if m = 0 then ⟨W₀.a,0,0,0⟩ else W₀

def slowFactor (e : ℝ) (m : ℕ) := if m = 0 then 0 else e

def ellipticPair (p : Data) (i j : ℕ) :=
  hessianValue p.R.f (entryPoint p) (rootSlope p i) 1 (rootSlope p j) 1

def waveSource (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical)
    (i j : ℕ) (F₀ : Scalar) (t : ℝ) :=
  hessianValue F₀ (rowPoint p A e t)
    (waveFast p n e τ A k i t) (waveSlow p n e τ A k i t)
    (waveFast p n e τ A k j t) (waveSlow p n e τ A k j t)

structure WavePair (p : Data) (n l : ℕ) (K b C M e τ T δ N D₀ H : ℝ) (A : ℝ → ℝ) (k : Critical)
    (i j : ℕ) (Y : Path) : Prop extends WaveLaunch p n l K b C M e τ T δ A k where
  stable : RootStability p δ N
  cubic : CubicForces p l K b C M D₀ H
  first : 0 < i
  second : 0 < j
  left : keeps n i
  right : keeps n j
  mixed : MixedPulse p n e τ T A k (modeLabel i) (modeLabel j) Y

theorem WaveCap.row (h : WaveCap W₀ τ T C) (m : ℕ) : WaveCap (W₀.row m) τ T C := by
  rw [WaveMatrix.row]
  split
  · refine ⟨h.positive,fun t ht => ⟨(h.bound _ ht).1,?_⟩⟩
    simp [h.positive.le]
  exact h

namespace WavePair
variable (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
include g

theorem seed_slow (m : ℕ) : (Y τ).snd m = 0 := by rw [g.mixed.seed]; rfl

theorem seed_fast (m : ℕ) : (Y τ).fst m =
    inverseRow p m * (if keeps n m then pairWeight p i j m * ellipticPair p i j else 0) := by
  rw [g.mixed.seed,pairStart,pt_fst,rootQuadratic,g.stable.pair_single g.data g.first g.left,
    g.stable.pair_single g.data g.second g.right,g.domain.sections.inverse_coordinate,P_apply,
    g.cubic.entry_axes g.domain.sections]
  rfl

theorem loads (ht : t ∈ Icc τ T) (m : ℕ) :
    let Z := pairDrive p n e τ A k (modeLabel i) (modeLabel j) t
    Z.fst m = (if keeps n m then pairWeight p i j m * waveSource p n e τ A k i j p.R.f t
      else 0) ∧
    Z.snd m = slowFactor e m * (if keeps n m then
      pairWeight p i j m * waveSource p n e τ A k i j p.R.g t else 0) := by
  dsimp only [pairDrive]
  rw [loadPair_apply,pt_fst,pt_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Q_apply,P_apply,P_apply,
    g.single g.first ht,g.single g.second ht,homPair,
    g.cubic.flat_axes g.toWaveWindow g.cubic.budget4.scalar.1 ht,
    g.cubic.flat_axes g.toWaveWindow g.cubic.budget4.scalar.2 ht]
  by_cases hm : m = 0
  · simp only [hm,slowFactor,↓reduceIte,zero_mul,mul_zero,waveSource,and_self]
  rw [slowFactor,ite_eq_right hm,ite_eq_right hm]; exact ⟨rfl,rfl⟩

theorem slow_zero (ht : t ∈ Icc τ T) : (Y t).snd 0 = 0 := by
  refine (g.mixed.evolution.2.2.2.2 0).2.zero_load ht (g.seed_slow _) ?_
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  dsimp only
  rw [WithLp.add_snd,lp.coeFn_add,Pi.add_apply,(g.loads hs' 0).2,slowFactor,ite_eq_left rfl,
    zero_mul,add_zero,g.rhs_apply g.small (g.range (g.span hs')),pt_snd,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,Q_apply,ite_eq_left rfl,mul_zero]

theorem forced (hk : keeps n m) :
    ForcedRow ((waveMatrix p A e).row m) e (μ p m) τ T (fun t => (Y t).fst m)
      (fun t => (Y t).snd m)
      (fun t => pairWeight p i j m * waveSource p n e τ A k i j p.R.f t)
      (fun t => slowFactor e m * (pairWeight p i j m * waveSource p n e τ A k i j p.R.g t)) := by
  have hc := g.mixed.evolution.2.1
  refine ⟨(fastRow m).continuous.comp_continuousOn hc,
    (slowRow m).continuous.comp_continuousOn hc,fun t ht => ?_⟩
  have hu := Ioo_subset_Icc_self ht
  have hv := g.range (g.span hu)
  have hx := g.mixed.evolution.ode ht m
  dsimp only at hx
  rw [WithLp.add_fst,WithLp.add_snd,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,
    (g.loads hu m).1,(g.loads hu m).2,ite_eq_left hk,ite_eq_left hk,g.rhs_apply g.small hv,
    pt_fst,pt_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Q_apply,P_apply,P_apply,
    ite_eq_left hk,ite_eq_left hk,g.jac_scalar g.extra.scalar.1 g.small hv (g.band _ hu),
    g.jac_scalar g.extra.scalar.2 g.small hv (g.band _ hu)] at hx
  by_cases hm : m = 0
  · subst m
    simp only [WaveMatrix.fast,WaveMatrix.slow,WaveMatrix.row,waveMatrix,↓reduceIte,
      Pi.zero_apply,g.slow_zero hu,mul_zero,zero_mul,add_zero,zero_add,add_assoc] at hx ⊢
    exact hx
  rw [ite_eq_right hm] at hx
  rw [WaveMatrix.row,ite_eq_right hm]
  simp only [WaveMatrix.fast,WaveMatrix.slow,waveMatrix,add_assoc] at hx ⊢
  exact hx

end WavePair

end FoldManifolds
