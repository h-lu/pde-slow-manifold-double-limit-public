module
public import Solution.Pairs.Integrating
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of the low row coefficients and of the two interaction sources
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

def transverseRate (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (m : ℕ) (t : ℝ) :=
  ((waveMatrix p A e).row m).normalRate e (μ p m) t (waveRatio p n e τ A k m t)

def normalWeight (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (m : ℕ) :=
  reverseGrowth (transverseRate p n e τ A k m) τ

def transverse (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (m : ℕ) (Y : Path) :=
  normalPart (fun t => (Y t).fst m) (fun t => (Y t).snd m) (waveRatio p n e τ A k m)

def rowIntegrand (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical)
    (i j m : ℕ) (t : ℝ) :=
  normalWeight p n e τ A k m t *
    (waveSource p n e τ A k i j p.R.f t -
      waveRatio p n e τ A k m t * (e*waveSource p n e τ A k i j p.R.g t))

def pairTest (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical)
    (i j m : ℕ) (t : ℝ) :=
  inverseRow p m * ellipticPair p i j + ∫ s in τ..t, rowIntegrand p n e τ A k i j m s

theorem WaveWindow.point_cont (g : WaveWindow p l K b C M e τ T A) :
    ContinuousOn (rowPoint p A e) (Icc τ T) :=
  g.scalar.continuous.prodMk ((show Continuous (clock p e) by unfold clock; fun_prop).continuousOn.prodMk
    continuousOn_const)

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem source_cont (hi : 0 < i) (hj : 0 < j) (hk : keeps n i) (hk' : keeps n j)
    (hf : ScalarBudget (l+4) b D₀ f₀) :
    ContinuousOn (waveSource p n e τ A k i j f₀) (Icc τ T) := by
  have hv {i : ℕ} (hi : 0 < i) (hk : keeps n i) :
      ContinuousOn (fun t => fieldVector (waveFast p n e τ A k i t)
        (waveSlow p n e τ A k i t)) (Icc τ T) :=
    (g.harmonic hi hk).fst.prodMk ((g.harmonic hi hk).snd.prodMk continuousOn_const)
  have hh : ContinuousOn (fderiv ℝ (fderiv ℝ f₀)) (closedBall 0 b) :=
    fun x hx => (((hf.2 _ hx).1.fderiv_right (m := ∞) (by simp)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  exact ((hh.comp g.point_cont (fun _ ht => g.in_box ht)).clm_apply (hv hi hk)).clm_apply
    (hv hj hk')

theorem normal_cont (hm : keeps n m) :
    ContinuousOn (transverseRate p n e τ A k m) (Icc τ T) := by
  have hc (F : Scalar) (hf : ScalarBudget (l+2) b C F) :
      ContinuousOn (fun t => partialScalar F eU (rowPoint p A e t)) (Icc τ T) :=
    fun t ht => ((hf.partial norm_eU).2 _ (g.in_box ht)).1.continuousAt.comp_continuousWithinAt
      (g.point_cont t ht)
  have ha : ContinuousOn ((waveMatrix p A e).row m).a (Icc τ T) := by
    rw [WaveMatrix.row]; split <;> exact hc _ g.extra.scalar.1
  have hb : ContinuousOn ((waveMatrix p A e).row m).c (Icc τ T) := by
    rw [WaveMatrix.row]; split
    · exact continuousOn_const
    exact hc _ g.extra.scalar.2
  exact (continuousOn_const.add ha).sub (((g.ratio_line hm).cont.mul continuousOn_const).mul hb)

theorem factor_cont (hm : keeps n m) : ContinuousOn (normalWeight p n e τ A k m) (Icc τ T) :=
  (reverseGrowth_curve (g.normal_cont hm) g.endTime.1).1

theorem factor_le (hk : keeps n m) (hm : m ≤ 2) (ht : t ∈ Icc τ T) :
    normalWeight p n e τ A k m t ≤ Real.exp (normalCap p C*(t-τ)) :=
  reverseGrowth_le ht (fun _ hs => g.normal_bound hk hm hs)

theorem factor_diff (h : HighZone p C e j) (hk : keeps n m) (hm : m ≤ 2)
    (ht : t ∈ Icc τ T) :
    |normalWeight p n e τ A k m t-1| *highFade p e j (t-τ) ≤ normalCap p C*(t-τ) :=
  reverseGrowth_error h.pos h.scale ht fun _ hs => g.normal_bound hk hm hs

end WaveLaunch

end FoldManifolds
