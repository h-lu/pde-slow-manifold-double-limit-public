module
public import Solution.Budgeted.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of the centered series on the wider observation interval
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

theorem BandChain.centered_series (g : BandChain p l b C M e H N R)
    (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    ColumnControl p (N^6) (activeHigh p n e x)
      (centered x.fst (activeHigh p n e x) (fun j => readStep n f j x)) := by
  intro j i hi
  by_cases hj : J p e ≤ j ∧ keeps n j
  · have hh := hf.mixed hx hj
    have ht := wide_step hx
    have hu := ((g.wide n j hj.1 hj.2 _ ht _ (hf.extended hx j).continuous
      (fun _ ht => (hf.extended hx j).fluc ht) _ _ hh _ ht).2 i hi).2
    have h₀ : (readStep n f j x x.fst).snd j = activeHigh p n e x j := hh.data.1
    simpa only [tilt_self,selectedSlow,one_smul,h₀,centered,rowDecay] using hu
  have hz : activeHigh p n e x j = 0 := high_inactive (clip_mem_ballN n hx.2) hj
  simp only [centered,hf.inactive hx hj,Pi.zero_apply,hz,zero_smul,show pt 0 0 = 0 by rfl,
    sub_self,obs_zero hi.2,norm_zero,abs_zero,mul_zero,le_refl]

theorem BandChain.centered_limit (g : BandChain p l b C M e H N R)
    (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    Tendsto (fun j => centeredPrefix p n e f j x) atTop (𝓝 (centeredLimit p n e f x)) := by
  have hh := (g.centered_series hf hx).summable g.initial.order
  have ht := (partialPath_tendsto hh (started p n e f x.snd)).sub
    ((ptSlow.continuous.tendsto (activeHigh p n e x)).comp (P_tendsto (activeHigh p n e x)))
  rw [centeredLimit,hf.sum _ hx,add_sub_cancel_left]
  exact ht


end FoldManifolds

