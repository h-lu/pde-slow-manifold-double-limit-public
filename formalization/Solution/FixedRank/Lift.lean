module
public import Solution.FixedRank.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the active labels and the observed clock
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

theorem BandChain.prefix_recovery (g : BandChain p l b C M e H N R)
    (h : CutDomain p l K b C) (hr : RootDomain p δ)
    (hs : Starter p n e A k f) (hg : EntranceData p n k) (hf : WideSteps p n e f)
    (hgap : SeedGap p e (forceLip p l b C)) (hx : x ∈ wideSet p e) (hy : y ∈ wideSet p e)
    (ht : x.fst = y.fst) (j : ℕ) :
    ‖activeLow p n e x.snd - activeLow p n e y.snd‖ ≤ activeCost p l b C e *
      ‖readPrefix p n e f j x x.fst - readPrefix p n e f j y y.fst‖ := by
  have he := g.parameter
  have hl := (hf.terminal_low hx he.1.le j).sub (hf.terminal_low hy he.1.le j)
  apply (hs.recover hg h hr he hgap hx.2 hy.2 hl).trans
  rw [activeCost,mul_assoc,← ht]
  exact mul_le_mul_of_nonneg_left (h.forward_depend he (hf.extended hx j) (hf.extended hy j)
    (wide_step hx) (right_mem_Icc.mpr hx.1.2.le)) (Real.sqrt_nonneg _)

theorem BandChain.observation_limit (g : BandChain p l b C M e H N R)
    (h : CutDomain p l K b C) (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    Tendsto (fun j => readPrefix p n e f j x x.fst) atTop
      (𝓝 (base n f.ψ x - meanPath p e x.fst)) := by
  rw [hf.sum _ hx,add_sub_cancel_left]
  exact partialPath_tendsto ((g.centered_series hf hx).summable h.order) _

theorem BandChain.active_recovery (g : BandChain p l b C M e H N R)
    (h : CutDomain p l K b C) (hr : RootDomain p δ)
    (hs : Starter p n e A k f) (hg : EntranceData p n k) (hf : WideSteps p n e f)
    (hgap : SeedGap p e (forceLip p l b C)) (hx : x ∈ wideSet p e) (hy : y ∈ wideSet p e)
    (ht : x.fst = y.fst) :
    ‖activeLow p n e x.snd - activeLow p n e y.snd‖ ≤ activeCost p l b C e *
      ‖base n f.ψ x - base n f.ψ y‖ := by
  have hu := ((g.observation_limit h hf hx).sub (g.observation_limit h hf hy)).norm.const_mul
    (activeCost p l b C e)
  rw [show meanPath p e x.fst = meanPath p e y.fst by rw [ht],
    sub_sub_sub_cancel_right] at hu
  exact ge_of_tendsto hu (Eventually.of_forall fun j =>
    g.prefix_recovery h hr hs hg hf hgap hx hy ht j)

namespace BandPlan
variable (q : BandPlan p l n K b C M e H N E₀ S)
include q

theorem fluctuation (hx : x ∈ wideSet p e) :
    fluc n (FoldManifolds.base n (S.m e n).ψ x - meanPath p e x.fst) :=
  fluc_of_limit (q.chain.observation_limit q.force.toCutDomain q.wide hx) fun j =>
    (q.wide.extended hx j).fluc (wide_step hx)

theorem base_retained (hx : x ∈ wideSet p e) :
    retained n (FoldManifolds.base n (S.m e n).ψ x) := by
  have hu := restrictPair_of_retained (q.fluctuation hx).1
  rw [map_sub,meanPath_restricted] at hu
  have he := sub_left_inj.mp hu
  exact ⟨congrArg WithLp.fst he,congrArg WithLp.snd he⟩

theorem restrict_lift (hx : x ∈ wideSet p e) :
    restrictPair n (lift n (S.m e n).ψ x) = FoldManifolds.base n (S.m e n).ψ x := by
  change restrictPair n (FoldManifolds.base n (S.m e n).ψ x + slowAxis (x.snd-clip n x.snd)) = _
  rw [map_add,slowAxis_difference,add_zero,restrictPair_of_retained (q.base_retained hx)]

theorem base_difference (hx : x ∈ wideSet p e) (hy : y ∈ wideSet p e) :
    ‖FoldManifolds.base n (S.m e n).ψ x - FoldManifolds.base n (S.m e n).ψ y‖ ≤
      ‖lift n (S.m e n).ψ x - lift n (S.m e n).ψ y‖ := by
  rw [← q.restrict_lift hx,← q.restrict_lift hy,← map_sub]
  exact restrictPair_norm _ _

theorem clock (hx : x ∈ wideSet p e) :
    bMean (lift n (S.m e n).ψ x) = FoldManifolds.clock p e x.fst := by
  have hc := (q.fluctuation hx).2
  simp only [bMean,WithLp.sub_snd,lp.coeFn_sub,Pi.sub_apply,meanPath,pt_snd,flat_apply,
    ite_true,sub_eq_zero] at hc
  simp only [lift,bMean,WithLp.add_snd,lp.coeFn_add,Pi.add_apply,pt_snd,ext_zero_apply,
    add_zero,hc]

theorem time_recovery (hx : x ∈ wideSet p e) (hy : y ∈ wideSet p e) :
    |x.fst-y.fst| ≤ e⁻¹ * ‖lift n (S.m e n).ψ x - lift n (S.m e n).ψ y‖ := by
  have he := q.chain.parameter.1
  rw [← div_eq_inv_mul,le_div_iff₀ he,mul_comm,← show |e*(x.fst-y.fst)| = e*|x.fst-y.fst| by rw [abs_mul,abs_of_pos he]]
  let g := lift n (S.m e n).ψ
  have hi : e*(x.fst-y.fst) = bMean (g y - g x) := by
    change _ = bMeanCL (g y - g x)
    rw [map_sub]
    change _ = bMean (g y) - bMean (g x)
    rw [q.clock hy,q.clock hx,FoldManifolds.clock,FoldManifolds.clock]
    ring
  rw [hi,norm_sub_rev]
  exact (coord_le _ _).trans (WithLp.norm_snd_le _ _)

theorem smooth_lift (hx : x ∈ jetDomain p e) :
    ContDiffAt ℝ 1 (lift n (S.m e n).ψ) x := by
  rw [funext (lift_decomposition p n e (S.m e n))]
  exact ((q.smooth.1 _ hx).add (clock_contDiff p e).contDiffAt).add
    (slowAxis.contDiff.comp (labelCL.contDiff.sub
      ((activeLow p n e).contDiff.comp labelCL.contDiff))).contDiffAt

end BandPlan


end FoldManifolds

