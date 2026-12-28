module
public import Solution.Duration.Linearize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of the first time under a transverse perturbation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M R L t r δ d H c a u s T : ℝ}
  {S : Family} {y z v w : W} {x x' h : D} {V : Set D} {A B : Col}

namespace FirstFamily
variable (q : FirstFamily p e c K S)
include q

theorem uniform_derivative : UniformContinuousOn (fderiv ℝ (lifted S e pde))
    (strip (horizon p e) p.r) :=
  UniformCharts.uniform_deriv (g := fun n => (S.m e n).ψ) q.uniform (by linarith [q.radius])

theorem local_rise (n : ℕ) (hw : ‖w‖ < p.r)
    (ht : t ∈ Icc (sectionTime S e n w) (horizon p e))
    (hd : ∀ s ∈ Icc (sectionTime S e n w) t,
      dist (sectionCol S e n w) (fderiv ℝ (lifted S e n) (par s w)) < c/2) :
    c/2 * (t-sectionTime S e n w) ≤ meanAlong S e n w t - p.ρ := by
  have hh (s : ℝ) (hs : s ∈ Icc (sectionTime S e n w) t) := q.derivative n hw
    (t := s) ⟨(q.interval n hw).1.le.trans hs.1,hs.2.trans ht.2⟩
  have he : ContinuousOn (meanAlong S e n w) (Icc (sectionTime S e n w) t) :=
    fun s hs => (hh s hs).continuousAt.continuousWithinAt
  rw [← (q.first n hw).2.1]
  refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv he
    (fun s hs => (hh s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_) _ (left_mem_Icc.mpr ht.1) _ (right_mem_Icc.mpr ht.1) ht.1
  have hs' := interior_subset hs
  rw [(hh s hs').deriv]
  have ha := hd s hs'
  rw [dist_eq_norm] at ha
  have hb := (le_abs_self _).trans (aMean_speed_diff (sectionCol S e n w)
    (fderiv ℝ (lifted S e n) (par s w)))
  linarith [q.positive n hw]

theorem no_delay (n m : ℕ) (hw : ‖w‖ < p.r) (hδ : 0 < δ)
    (hu : ∀ x ∈ strip (horizon p e) p.r, ∀ y ∈ strip (horizon p e) p.r,
      dist x y ≤ δ → dist (fderiv ℝ (lifted S e n) x) (fderiv ℝ (lifted S e n) y) < c/2)
    (hv : ∀ x ∈ strip (horizon p e) p.r,
      dist (lifted S e n x) (lifted S e m x) < c/2 * δ) :
    sectionTime S e m w ≤ sectionTime S e n w + δ := by
  by_contra! hd
  let a := sectionTime S e n w
  let b := a + δ
  have ha : 0 < a := (q.interval n hw).1
  have ht : b ∈ Icc a (horizon p e) :=
    ⟨le_add_of_nonneg_right hδ.le,hd.le.trans (q.interval m hw).2.le⟩
  have he := q.local_rise n hw ht (fun s hs => hu _ (q.point n hw) _
    ⟨⟨ha.le.trans hs.1,hs.2.trans ht.2⟩,hw⟩ (by
      rw [sectionPoint,fixed_time_dist,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact sub_le_iff_le_add'.mpr hs.2))
  have hi : b ∈ Ico 0 (sectionTime S e m w) := ⟨ha.le.trans ht.1,hd⟩
  have hl := (q.first m hw).2.2 _ hi
  have hr := hv (par b w) ⟨⟨hi.1,ht.2⟩,hw⟩
  rw [dist_eq_norm] at hr
  have hh : meanAlong S e n w b - meanAlong S e m w b < c/2 * δ :=
    ((le_abs_self _).trans (aMean_difference _ _)).trans_lt hr
  have hb : b-sectionTime S e n w = δ := add_sub_cancel_left a δ
  rw [hb] at he
  linarith

theorem times_uniform :
    TendstoUniformlyOn (sectionTime S e) (sectionTime S e pde) atTop (ball 0 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hc := q.speed
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp q.uniform_derivative (c/6) (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hr hε)
  obtain ⟨hδ₁,hδ₂⟩ := lt_min_iff.mp hδ'
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.uniform.2.1 (c/2*δ) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp q.uniform.2.2.1 (c/6) (by positivity)] with n hn hd w hw
  have hw' := mem_ball_zero_iff.mp hw
  have hb := q.no_delay pde n hw' hδ (fun x hx y hy hxy =>
    (hu _ hx _ hy (hxy.trans_lt hδ₁)).trans (by linarith)) (fun x hx => hn _ (q.large hx))
  have ha := q.no_delay n pde hw' hδ (fun x hx y hy hxy => by
    let A := fderiv ℝ (lifted S e n)
    let B := fderiv ℝ (lifted S e pde)
    have hx' : dist (A x) (B x) < c/6 := by rw [dist_comm]; exact hd _ (q.large hx)
    have hy' : dist (B y) (A y) < c/6 := hd _ (q.large hy)
    have hd' : dist (B x) (B y) < c/6 := hu _ hx _ hy (hxy.trans_lt hδ₁)
    exact (dist_triangle (A x) (B x) (A y)).trans_lt
      (by linarith [dist_triangle (B x) (B y) (A y)]))
    (fun x hx => by rw [dist_comm]; exact hn _ (q.large hx))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end FirstFamily



namespace FirstFamily
variable (q : FirstFamily p e c K S)
include q

theorem columns_uniform :
    TendstoUniformlyOn (sectionCol S e) (sectionCol S e pde) atTop (ball 0 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp q.uniform_derivative (ε/2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.times_uniform r hr,
    Metric.tendstoUniformlyOn_iff.mp q.uniform.2.2.1 (ε/2) (half_pos hε)] with n hn hd w hw
  have hw' := mem_ball_zero_iff.mp hw
  refine lt_of_le_of_lt (dist_triangle _ (fderiv ℝ (lifted S e pde) (sectionPoint S e n w)) _)
    (lt_of_lt_of_eq (add_lt_add ?_ (hd _ (q.large (q.point n hw')))) (add_halves ε))
  exact hu _ (q.point pde hw') _ (q.point n hw') (by
    rw [sectionPoint,sectionPoint,fixed_time_dist]; exact hn _ hw)

theorem d_times_uniform :
    TendstoUniformlyOn (fun n => fderiv ℝ (sectionTime S e n))
      (fderiv ℝ (sectionTime S e pde)) atTop (ball 0 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have := q.speed
  have := q.pos
  have hp : 0 < (K/c+1)/c := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.columns_uniform
    (ε/((K/c+1)/c)) (by positivity)] with n hn w hw
  rw [dist_eq_norm]
  refine (q.duration_sensitivity pde n (mem_ball_zero_iff.mp hw)).trans_lt
    ((lt_div_iff₀ hp).mp ?_)
  rw [← dist_eq_norm]; exact hn w hw

end FirstFamily


end FoldManifolds
