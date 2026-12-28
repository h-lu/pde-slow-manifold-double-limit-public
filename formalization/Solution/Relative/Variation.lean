module
public import Solution.Relative.Starting
public import Solution.Raw.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The relative starting estimate in every label direction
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

theorem Starter.weighted_column (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (h : CutDomain p l K b C) (hr : RootDomain p δ) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
    (hb : StartingCut p e (forceLip p l b C) H) (hs : StartSmooth p n e f)
    (hw : ‖w‖ < 2*p.r) (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e) (v : W) :
    pastWeight p e τ (J p e-1) t *
        ‖fderiv ℝ (starterMap p n e f) (par t w) (par 0 v)‖ ≤
      Real.exp (barrierExponent p (forceLip p l b C)/e) *
        ‖fderiv ℝ (starterMap p n e f) (par τ w) (par 0 v)‖ := by
  have slope (s) (hs' : s ∈ stepInterval p e) :=
    (label_chain ((hs _ hs' _ hw).differentiableAt one_ne_zero) v).tendsto_slope_zero_right.norm
  have hc : ContinuousAt (fun a : ℝ => ‖w+a • v‖) 0 := by fun_prop
  refine le_of_tendsto_of_tendsto ((slope _ ht).const_mul _) ((slope _ hτ).const_mul _) ?_
  filter_upwards [(hc.eventually (gt_mem_nhds (by simpa using hw))).filter_mono
    nhdsWithin_le_nhds] with a ha
  simp only [par_fst,par_snd,add_zero,zero_smul,zero_add,norm_smul]
  rw [mul_left_comm,mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (hf.weighted hg h hr he he' hb ha hw hτ ht) (norm_nonneg _)

end FoldManifolds

