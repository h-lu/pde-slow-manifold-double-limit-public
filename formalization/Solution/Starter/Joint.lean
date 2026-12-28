module
public import Solution.Starter.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint differentiability in the Hilbert sum of time and label directions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {l u t : ℝ} {Z V : W → Path} {S : Set W} {w : W} {x : D}

def chartCol (v : E) (A : W →L[ℝ] E) : Col :=
  timeCL.smulRight v + A ∘L labelCL

theorem chartCol_apply (v : E) (A : W →L[ℝ] E) (x : D) :
    chartCol v A x = x.fst • v + A x.snd := rfl

theorem joint_derivative {T : Set (ℝ × W)} {v : E} {A : ℝ × W → W →L[ℝ] E}
    (ht : T ∈ 𝓝 (x.fst,x.snd)) (hv : HasDerivAt (Z x.snd) v x.fst)
    (ha : ContinuousAt A (x.fst,x.snd))
    (hd : ∀ z ∈ T, HasFDerivAt (fun w => Z w z.1) (A z) z.2) :
    HasFDerivAt (fun y : D => Z y.snd y.fst) (chartCol v (A (x.fst,x.snd))) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h₀ := half_pos hc
  obtain ⟨d,hd₀,hu⟩ := Metric.eventually_nhds_iff.mp
    (Eventually.and (eventually_mem_set.mpr ht) (Metric.tendsto_nhds.mp ha (c/2) h₀))
  filter_upwards [(timeCL.continuous.tendsto x).eventually
      (hv.hasFDerivAt.isLittleO.bound h₀),Metric.ball_mem_nhds x hd₀] with y hy hy'
  have ha₀ : ‖y.fst-x.fst‖ ≤ ‖y-x‖ := WithLp.norm_fst_le _ (y-x)
  have hb₀ : ‖y.snd-x.snd‖ ≤ ‖y-x‖ := WithLp.norm_snd_le _ (y-x)
  rw [mem_ball,dist_eq_norm] at hy'
  have hn (w : W) (hw : w ∈ ball x.snd d) :
      (y.fst,w) ∈ T ∧ ‖A (y.fst,w)-A (x.fst,x.snd)‖ < c/2 := by
    rw [← dist_eq_norm]
    exact hu (by rw [Prod.dist_eq]; exact max_lt (by rw [dist_eq_norm]; exact ha₀.trans_lt hy') hw)
  let a := A (x.fst,x.snd)
  have hi := (convex_ball x.snd d).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun w => Z w y.fst-a w) (f' := fun w => A (y.fst,w)-a)
    (C := c/2) (fun w hw => ((hd _ (hn w hw).1).sub a.hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hn w hw).2.le) (mem_ball_self hd₀)
    (show y.snd ∈ ball _ d by rw [mem_ball,dist_eq_norm]; exact hb₀.trans_lt hy')
  rw [sub_sub_sub_comm,← map_sub] at hi
  change ‖Z x.snd y.fst-Z x.snd x.fst-(y.fst-x.fst) • v‖ ≤ c/2*‖y.fst-x.fst‖ at hy
  rw [chartCol_apply,WithLp.sub_fst,WithLp.sub_snd,
    show Z y.snd y.fst-Z x.snd x.fst-((y.fst-x.fst) • v+a (y.snd-x.snd)) =
      (Z y.snd y.fst-Z x.snd y.fst-a (y.snd-x.snd)) +
        (Z x.snd y.fst-Z x.snd x.fst-(y.fst-x.fst) • v) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (hi.trans (mul_le_mul_of_nonneg_left hb₀ h₀.le))
    (hy.trans (mul_le_mul_of_nonneg_left ha₀ h₀.le))).trans_eq (by ring))

theorem chart_smooth {T : Set (ℝ × W)} {A : ℝ × W → W →L[ℝ] E}
    (ho : IsOpen T) (ht : (x.fst,x.snd) ∈ T)
    (hv : ∀ y ∈ T, HasDerivAt (Z y.2) (V y.2 y.1) y.1)
    (hd : ∀ z ∈ T, HasFDerivAt (fun w => Z w z.1) (A z) z.2)
    (hc : ContinuousOn (fun y : ℝ × W => V y.2 y.1) T)
    (ha : ContinuousOn A T) :
    ContDiffAt ℝ 1 (fun y : D => Z y.snd y.fst) x := by
  let f := fun y : D => (y.fst,y.snd)
  have hf : Continuous f := timeCL.continuous.prodMk labelCL.continuous
  have h₁ : ContinuousOn (fun z => chartCol (V z.2 z.1) (A z)) T :=
    ((ContinuousLinearMap.smulRightL ℝ D E timeCL).continuous.comp_continuousOn hc).add
      (ha.clm_comp continuousOn_const)
  exact contDiffAt_one_iff.mpr ⟨_,_,(ho.preimage hf).mem_nhds ht,
    h₁.comp hf.continuousOn (mapsTo_preimage _ _),fun y hy =>
      joint_derivative (ho.mem_nhds hy) (hv _ hy) (ha.continuousAt (ho.mem_nhds hy)) hd⟩


end FoldManifolds

