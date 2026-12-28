module
public import Solution.Starter.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The surrounding starting map and its uniform weak derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {D₀ R E₀ C₀ : ℝ}

def extendStart (p : Data) (e : ℝ) (f : Frame) :=
  { f with start := fun w => reflected (past p e) (last p e) (f.start w) }

def RegularStart (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (m : Frame) :=
  ∃ f, Starter p n e A k f ∧ m.start = (extendStart p e f).start

theorem Starter.extend (hf : Starter p n e A k f) :
    Starter p n e A k (extendStart p e f) := by
  intro w hw hl
  obtain ⟨hy,hi⟩ := hf _ hw hl
  have he : EqOn (f.start w) ((extendStart p e f).start w) (stepInterval p e) :=
    fun _ ht => (reflected_same ht _).symm
  exact ⟨hy.congr_path he,(he (left_mem_Icc.mpr hy.evolution.1)).symm.trans hi⟩

theorem RegularStart.starter (hf : RegularStart p n e A k f) : Starter p n e A k f := by
  obtain ⟨g,hg,hf⟩ := hf
  intro w hw hl
  rw [hf]
  exact hg.extend w hw hl

theorem RegularStart.assemble (hf : RegularStart p n e A k f) :
    RegularStart p n e A k (withLabels p e (FoldManifolds.assemble p n e f)) := hf

theorem RootDomain.seed_derivative (h : RootDomain p δ) (hg : EntranceData p n k)
    (hw : ‖w‖ < 2*p.r) (hs : s ∈ Icc (-p.h) p.h) (z : W) (e : ℝ) (A : ℝ → ℝ) :
    ‖obs p s (fderiv ℝ (activeSeed p n e A k) w z)‖ ≤ (rootLip p+1) * ‖lower p s (ext z)‖ := by
  apply variation_bound (obsCL hs.2)
    ((activeSeed_smooth hg hw e A).differentiableAt one_ne_zero).hasFDerivAt z
  have hc : ContinuousAt (fun t : ℝ => ‖w + t • z‖) 0 := by fun_prop
  filter_upwards [self_mem_nhdsWithin,(hc.eventually (gt_mem_nhds (by simpa using hw))).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  refine (h.activeSeed_lip hg ht' hw hs e A).trans_eq ?_
  rw [add_sub_cancel_left,show ext (t • z) = t • ext z from extLI.map_smul _ _,
    lower_smul hs.2,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t from ht),mul_left_comm]

theorem Starter.column (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (hd : RootDomain p δ) (h : ForceJets p l K b C M) (g : StartGate p l b C δ e R E₀)
    (hw : ‖w‖ < 2*p.r) (ht : t ∈ stepInterval p e) (hs : s ∈ Icc (-p.h) p.h) (z : W) :
    ‖obs p s (labelDiff (started p n e f) t w z)‖ ≤ E₀ * ‖lower p s (ext z)‖ := by
  have hi := hf.initial hg hw
  have hv := h.derivative_path g.parameter g.small (hf.near hw) hi z
  have hx := h.weak g.parameter hv hs ht
  rw [hi.fderiv] at hx
  refine hx.trans ((mul_le_mul (h.le_cost ht) (hd.seed_derivative hg hw hs z e A)
    (norm_nonneg _) (flowCost_pos _ _ _ _ _).le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right g.column (norm_nonneg _)

theorem Starter.weak_path (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (hd : RootDomain p δ) (h : CutDomain p l K b C) (g : StartGate p l b C δ e R E₀)
    (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r) (ht : t ∈ stepInterval p e)
    (hs : s ∈ Icc (-p.h) p.h) :
    ‖obs p s (started p n e f w t - started p n e f v t)‖ ≤ E₀ * ‖lower p s (ext (w-v))‖ := by
  obtain ⟨hy,h₁⟩ := hf.lift hw
  obtain ⟨hz,h₂⟩ := hf.lift hv
  have hx := h.dependent g.parameter hs hy hz ht
  rw [h₁,h₂] at hx
  refine hx.trans ((mul_le_mul (h.le_cost ht) (hd.activeSeed_lip hg hw hv hs e A)
    (norm_nonneg _) (flowCost_pos _ _ _ _ _).le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right g.column (norm_nonneg _)


end FoldManifolds

