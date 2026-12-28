module
public import Solution.Pairs.Support
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The slope equation and the normal component in each low plane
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

def WaveMatrix.riccati (W₀ : WaveMatrix) (e L t r : ℝ) :=
  W₀.fast L t r 1 - r * W₀.slow e L t r 1

def WaveMatrix.normalRate (W₀ : WaveMatrix) (e L t r : ℝ) := -L+W₀.a t-r*e*W₀.c t

theorem WaveMatrix.riccati_eq (W₀ : WaveMatrix) (e L t r : ℝ) :
    W₀.riccati e L t r =
      -(1-e)*L*r + W₀.a t*r+W₀.b t-e*(W₀.c t*r+W₀.d t)*r := by
  unfold riccati fast slow
  ring

theorem WaveMatrix.normal_identity (W₀ : WaveMatrix) (e L t r a b c d : ℝ) :
    W₀.fast L t a b+c - (W₀.riccati e L t r*b+r*(W₀.slow e L t a b+d)) =
      W₀.normalRate e L t r * (a-r*b) + (c-r*d) := by
  unfold riccati fast slow normalRate
  ring

structure SlopeLine (W₀ : WaveMatrix) (e L τ T : ℝ) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Icc τ T)
  ode : ∀ t ∈ Ioo τ T, HasDerivAt φ (W₀.riccati e L t (φ t)) t

theorem WaveLine.slope_line (g : WaveLine W₀ e L τ T C R H φ ψ) :
    SlopeLine W₀ e L τ T (fun t => φ t / ψ t) := by
  refine ⟨g.fst.div g.snd (fun _ ht => (g.pos ht).ne'),fun t ht => ?_⟩
  have hz := (g.pos (Ioo_subset_Icc_self ht)).ne'
  obtain ⟨hf,hs⟩ := g.ode t ht
  convert hf.fun_div hs hz using 1
  unfold WaveMatrix.riccati WaveMatrix.fast WaveMatrix.slow
  field_simp

def normalPart (φ ψ χ : ℝ → ℝ) (t : ℝ) := φ t-χ t*ψ t

theorem ForcedRow.normal (g : ForcedRow W₀ e L τ T φ ψ φ' ψ')
    (h : SlopeLine W₀ e L τ T χ) (ht : t ∈ Ioo τ T) :
    HasDerivAt (normalPart φ ψ χ) (W₀.normalRate e L t (χ t) * normalPart φ ψ χ t +
      (φ' t-χ t*ψ' t)) t := by
  obtain ⟨hf,hs⟩ := g.ode t ht
  rw [normalPart,← WaveMatrix.normal_identity]
  exact hf.sub ((h.ode _ ht).mul hs)

def entryLine (p : Data) (m : ℕ) := if m = 0 then 0 else rootSlope p m
def waveRatio (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (m : ℕ) (t : ℝ) :=
  if m = 0 then 0 else waveFast p n e τ A k m t / waveSlow p n e τ A k m t

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem ratio_line (hm : keeps n m) :
    SlopeLine ((waveMatrix p A e).row m) e (μ p m) τ T (waveRatio p n e τ A k m) := by
  rcases m.eq_zero_or_pos with rfl|hp
  · rw [show waveRatio p n e τ A k 0 = fun _ => 0 by ext; simp [waveRatio]]
    refine ⟨continuousOn_const,fun t ht => ?_⟩
    simpa [WaveMatrix.riccati,WaveMatrix.row,WaveMatrix.fast,WaveMatrix.slow]
      using hasDerivAt_const t (0:ℝ)
  rw [WaveMatrix.row,ite_eq_right hp.ne',show waveRatio p n e τ A k m =
    fun t => waveFast p n e τ A k m t / waveSlow p n e τ A k m t by
    ext; simp [waveRatio,hp.ne']]
  exact (g.harmonic hp hm).slope_line

theorem ratio_start (hm : keeps n m) : waveRatio p n e τ A k m τ = entryLine p m := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simp [waveRatio,entryLine]
  rw [waveRatio,entryLine,ite_eq_right hp.ne',ite_eq_right hp.ne',
    (g.start_wave hp hm).1,(g.start_wave hp hm).2,div_one]

theorem ratio_row (hj : 0 < j) (hk : keeps n j) (ht : t ∈ Icc τ T) :
    waveFast p n e τ A k j t =
      waveRatio p n e τ A k j t * waveSlow p n e τ A k j t := by
  rw [waveRatio,ite_eq_right hj.ne',div_mul_cancel₀ _ ((g.harmonic hj hk).pos ht).ne']

theorem ratio_bound (hj : 0 < j) (hk : keeps n j) (ht : t ∈ Icc τ T) :
    |waveRatio p n e τ A k j t| ≤ waveTilt p C j := by
  have hx := g.harmonic hj hk
  rw [waveRatio,ite_eq_right hj.ne',abs_div,abs_of_pos (hx.pos ht),div_le_iff₀ (hx.pos ht)]
  exact hx.ratio ht

theorem ratio_cap (hk : keeps n m) (ht : t ∈ Icc τ T) :
    |waveRatio p n e τ A k m t| ≤ waveTilt p C 1 := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa [waveRatio] using (g.tilt Nat.one_pos).le
  exact (g.ratio_bound hp hk ht).trans (g.tilt_le hp)

theorem ratio_same (g' : WaveLaunch p m l K b C M e τ T δ A k')
    (hk : keeps n j) (hk' : keeps m j) (ht : t ∈ Icc τ T) :
    waveRatio p n e τ A k j t = waveRatio p m e τ A k' j t := by
  rcases j.eq_zero_or_pos with rfl|hp
  · simp [waveRatio]
  rw [waveRatio,waveRatio,(g.same g' hp hk hk' ht).1,(g.same g' hp hk hk' ht).2]

end WaveLaunch

end FoldManifolds
