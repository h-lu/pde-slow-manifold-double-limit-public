module
public import Solution.JetSum.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The prescribed sum on the enlarged observation set
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

def centeredLimit (p : Data) (n : ℕ) (e : ℝ) (f : Frame) : Chart := fun x =>
  base n f.ψ x - meanPath p e x.fst - ptSlow (activeHigh p n e x)

theorem remainder_formula (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) :
    remainder p n e f j = centeredLimit p n e f - centeredPrefix p n e f j := by
  funext x
  rw [Pi.sub_apply,centeredLimit,centeredPrefix_apply]
  change base n f.ψ x - meanPath p e x.fst - readPrefix p n e f j x x.fst -
      ptSlow (activeHigh p n e x - P j (activeHigh p n e x)) = _
  rw [map_sub]
  abel

theorem ChainGate.centered_series (g : ChainGate p l b C M e H N R)
    (h : CutDomain p l K b C) (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    ColumnControl p (N^6) (activeHigh p n e x)
      (centered x.fst (activeHigh p n e x) (fun j => readStep n f j x)) := by
  intro j i hi
  by_cases hj : J p e ≤ j ∧ keeps n j
  · have hh := hf.mixed hx hj
    have ht := wide_step hx
    have hu := ((h.mixed_estimate g.parameter (g.column _ hj.1).toStepGate ht
      (hf.extended hx j).continuous hh ht).2 i hi).2
    have h₀ : (readStep n f j x x.fst).snd j = activeHigh p n e x j := hh.data.1
    simpa only [sub_self,mul_zero,Real.exp_zero,one_smul,h₀,centered,rowDecay] using hu
  have hz : activeHigh p n e x j = 0 := high_inactive (clip_mem_ballN n hx.2) hj
  simp only [centered,hf.inactive hx hj,Pi.zero_apply,hz,zero_smul,show pt 0 0 = 0 by rfl,
    sub_self,obs_zero hi.2,norm_zero,abs_zero,mul_zero,le_refl]

theorem ChainGate.centered_limit (g : ChainGate p l b C M e H N R)
    (h : CutDomain p l K b C) (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    Tendsto (fun j => centeredPrefix p n e f j x) atTop (𝓝 (centeredLimit p n e f x)) := by
  have hh := (g.centered_series h hf hx).summable g.initial.order
  have ht := (partialPath_tendsto hh (started p n e f x.snd)).sub
    ((ptSlow.continuous.tendsto (activeHigh p n e x)).comp (P_tendsto (activeHigh p n e x)))
  rw [centeredLimit,hf.sum _ hx,add_sub_cancel_left]
  exact ht

end FoldManifolds

