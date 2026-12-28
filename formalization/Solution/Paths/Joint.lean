module
public import Solution.Paths.Reaction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating an evaluation in time and an independent Banach parameter
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {S : Set (ℝ × V)} {x : ℝ × V} {f : ℝ × V → B}
  {b : ℝ × V → B} {A : ℝ × V → V →L[ℝ] B}

def jointColumn (v : B) (L : V →L[ℝ] B) : ℝ × V →L[ℝ] B :=
  (ContinuousLinearMap.fst ℝ ℝ V).smulRight v + L ∘L ContinuousLinearMap.snd ℝ ℝ V

theorem jointColumn_apply (v : B) (L : V →L[ℝ] B) (x : ℝ × V) :
    jointColumn v L x = x.1 • v + L x.2 := rfl

theorem parameter_derivative {v : B} (hs : S ∈ 𝓝 x)
    (hv : HasDerivAt (fun t => f (t,x.2)) v x.1)
    (ha : ContinuousAt A x)
    (hd : ∀ z ∈ S, HasFDerivAt (fun w => f (z.1,w)) (A z) z.2) :
    HasFDerivAt f (jointColumn v (A x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h₀ := half_pos hc
  obtain ⟨d,hd₀,hu⟩ := Metric.eventually_nhds_iff.mp
    (Eventually.and (eventually_mem_set.mpr hs) (ha.eventually (Metric.ball_mem_nhds (A x) h₀)))
  filter_upwards [(continuous_fst.tendsto x).eventually
      (hv.hasFDerivAt.isLittleO.bound h₀),Metric.ball_mem_nhds x hd₀] with y hy hy'
  have ha₀ : ‖y.1-x.1‖ ≤ ‖y-x‖ := norm_fst_le (y-x)
  have hb₀ : ‖y.2-x.2‖ ≤ ‖y-x‖ := norm_snd_le (y-x)
  rw [mem_ball,dist_eq_norm] at hy'
  have hn (w : V) (hw : w ∈ ball x.2 d) :
      (y.1,w) ∈ S ∧ ‖A (y.1,w)-A x‖ < c/2 := by
    rw [← dist_eq_norm]
    exact hu (by rw [Prod.dist_eq]; exact max_lt (by rw [dist_eq_norm]; exact ha₀.trans_lt hy') hw)
  let a := A x
  have hi := (convex_ball x.2 d).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun w => f (y.1,w)-a w) (f' := fun w => A (y.1,w)-a)
    (C := c/2) (fun w hw => ((hd _ (hn w hw).1).sub a.hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hn w hw).2.le) (mem_ball_self hd₀)
    (show y.2 ∈ ball _ d by rw [mem_ball,dist_eq_norm]; exact hb₀.trans_lt hy')
  rw [sub_sub_sub_comm,← map_sub] at hi
  change ‖f (y.1,x.2)-f x-(y.1-x.1) • v‖ ≤ c/2*‖y.1-x.1‖ at hy
  rw [jointColumn_apply,Prod.fst_sub,Prod.snd_sub,
    show f y-f x-((y.1-x.1) • v+a (y.2-x.2)) =
      (f y-f (y.1,x.2)-a (y.2-x.2)) + (f (y.1,x.2)-f x-(y.1-x.1) • v) by abel]
  exact (norm_add_le _ _).trans ((add_le_add (hi.trans (mul_le_mul_of_nonneg_left hb₀ h₀.le))
    (hy.trans (mul_le_mul_of_nonneg_left ha₀ h₀.le))).trans_eq (by ring))

theorem parameter_smooth (hs : IsOpen S) (hx : x ∈ S)
    (hv : ∀ z ∈ S, HasDerivAt (fun t => f (t,z.2)) (b z) z.1)
    (hd : ∀ z ∈ S, HasFDerivAt (fun w => f (z.1,w)) (A z) z.2)
    (hc : ContinuousOn b S) (ha : ContinuousOn A S) :
    ContDiffAt ℝ 1 f x := by
  have hl : ContinuousOn (fun z => jointColumn (b z) (A z)) S :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × V) B
      (ContinuousLinearMap.fst ℝ ℝ V)).continuous.comp_continuousOn hc).add
      (ha.clm_comp continuousOn_const)
  exact contDiffAt_one_iff.mpr ⟨_,_,hs.mem_nhds hx,hl,fun _ hy =>
    parameter_derivative (hs.mem_nhds hy) (hv _ hy) (ha.continuousAt (hs.mem_nhds hy)) hd⟩

end FoldManifolds

