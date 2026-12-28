module
public import Solution.Recovery.Terminal
public import Solution.JetSum.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating the clock and the missing slow coordinates in the lift
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {a d P₀ : ℝ}

def slowAxis : W →L[ℝ] E := ptSlow ∘L extLI.toContinuousLinearMap

theorem slowAxis_norm (v : W) : ‖slowAxis v‖ = ‖v‖ := by
  change ‖pt 0 (ext v)‖ = _
  rw [pt_slow_norm,norm_ext]

theorem slowAxis_difference (n : ℕ) (v : W) : restrictPair n (slowAxis (v-clip n v)) = 0 := by
  change restrictPair n (pt 0 (ext (v-clip n v))) = _
  rw [restrictPair_apply,pt_fst,pt_snd,P_zero,← ext_clip,clip_sub,clip_idem,
    sub_self,ext_zero]; rfl

theorem meanPath_restricted (p : Data) (n : ℕ) (e t : ℝ) :
    restrictPair n (meanPath p e t) = meanPath p e t := by
  simp [restrictPair_apply,meanPath]

theorem clock_contDiff (p : Data) (e : ℝ) :
    ContDiff ℝ 1 (fun x : D => meanPath p e x.fst) :=
  ptSlow.contDiff.comp (flatLI.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul timeCL.contDiff)))

theorem clock_difference (p : Data) (e : ℝ) (x y : D) :
    meanPath p e x.fst - meanPath p e y.fst = ptSlow (flat (-e*(x.fst-y.fst))) := by
  rw [meanPath,meanPath,ptSlow_apply,pt_sub,sub_zero,← show flat (clock p e x.fst-clock p e y.fst) =
    flat (clock p e x.fst)-flat (clock p e y.fst) from flatLI.map_sub _ _]
  unfold clock
  ring_nf

theorem lift_decomposition (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (x : D) :
    lift n f.ψ x = centeredLimit p n e f x + meanPath p e x.fst +
      slowAxis (x.snd - activeLow p n e x.snd) := by
  change base n f.ψ x + slowAxis (x.snd-clip n x.snd) =
    base n f.ψ x - meanPath p e x.fst - slowAxis (clip n x.snd - activeLow p n e x.snd) +
    meanPath p e x.fst + _
  simp only [map_sub]
  abel

theorem activeHigh_low_zero (p : Data) (n : ℕ) (e : ℝ) (x : D) :
    P (J p e) (activeHigh p n e x) = 0 := by
  rw [activeHigh_apply,high_eq,P_sub,P_idem,sub_self]

theorem WideSteps.lift_start (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) :
    lift n f.ψ x = starterMap p n e f x + remainder p n e f (J p e) x +
      meanPath p e x.fst + slowAxis (x.snd - activeLow p n e x.snd) := by
  rw [lift_decomposition p n e f,remainder_formula,Pi.sub_apply,centeredPrefix_apply,
    activeHigh_low_zero, show pt 0 0 = 0 from rfl,sub_zero]
  rw [hf.start_eq hx le_rfl,show started p n e f x.snd x.fst = starterMap p n e f x by rfl,
    add_sub_cancel]

namespace JetPlan
variable (q : JetPlan p l n K b C M e H N E₀ S)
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

end JetPlan

end FoldManifolds
