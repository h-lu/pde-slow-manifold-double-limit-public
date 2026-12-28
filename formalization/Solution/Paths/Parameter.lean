module
public import Solution.Paths.Implicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Fréchet differentiation into a space of continuous paths
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {x : V} {S : Set V}
  {f : V → C(T,B)} {L : V → C(T,V →L[ℝ] B)}

def pathColumns (A : C(T,V →L[ℝ] B)) : V →L[ℝ] C(T,B) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => A t u,A.continuous.clm_apply continuous_const⟩
      map_add' := fun a b => ContinuousMap.ext fun t => map_add (A t) a b
      map_smul' := fun r a => ContinuousMap.ext fun t => map_smul (A t) r a }
    ‖A‖ (fun u => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((A t).le_opNorm u).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (norm_nonneg _)))

theorem pathColumns_norm (A : C(T,V →L[ℝ] B)) : ‖pathColumns A‖ ≤ ‖A‖ := by
  refine (pathColumns A).opNorm_le_bound (norm_nonneg A) fun u =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact ((A t).le_opNorm u).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (norm_nonneg _))

theorem pathColumns_continuous : Continuous (pathColumns (T := T) (V := V) (B := B)) := by
  suffices LipschitzWith 1 (pathColumns (T := T) (V := V) (B := B)) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have he : pathColumns a - pathColumns b = pathColumns (a-b) :=
    ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  rw [dist_eq_norm (pathColumns a) (pathColumns b),dist_eq_norm a b,he]
  simpa using pathColumns_norm (a-b)

theorem derivative_path_columns (hs : S ∈ 𝓝 x) (hc : ContinuousAt L x)
    (hd : ∀ y ∈ S, ∀ t, HasFDerivAt (fun z => f z t) (L y t) y) :
    HasFDerivAt f (pathColumns (L x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc'
  obtain ⟨d,hd₀,hu⟩ := Metric.eventually_nhds_iff.mp
    (Eventually.and (eventually_mem_set.mpr hs) (hc.eventually (Metric.ball_mem_nhds (L x) hc')))
  filter_upwards [Metric.ball_mem_nhds x hd₀] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have h₀ (z : V) (hz : z ∈ ball x d) : ‖L z t-L x t‖ ≤ c := by
    have h₁ := (hu hz).2
    rw [dist_eq_norm (L z) (L x)] at h₁
    exact ((L z-L x).norm_coe_le_norm t).trans h₁.le
  have h₁ := (convex_ball x d).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun z => f z t - L x t z) (f' := fun z => L z t - L x t)
    (C := c) (fun z hz => ((hd z (hu hz).1 t).sub (L x t).hasFDerivAt).hasFDerivWithinAt)
    h₀ (mem_ball_self hd₀) hy
  rw [sub_sub_sub_comm,← map_sub] at h₁
  exact h₁

theorem smooth_path_columns (hs : IsOpen S) (hx : x ∈ S) (hc : ContinuousOn L S)
    (hd : ∀ y ∈ S, ∀ t, HasFDerivAt (fun z => f z t) (L y t) y) :
    ContDiffAt ℝ 1 f x :=
  contDiffAt_one_iff.mpr ⟨_,_,hs.mem_nhds hx,
    pathColumns_continuous.comp_continuousOn hc,fun _ hy =>
      derivative_path_columns (hs.mem_nhds hy) (hc.continuousAt (hs.mem_nhds hy)) hd⟩

end FoldManifolds
