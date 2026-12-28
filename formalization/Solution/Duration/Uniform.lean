module
public import Solution.Duration.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of both normalized chart jets under the fixed-parameter limit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M R L t r δ d H c a u s T : ℝ}
  {S : Family} {y z v w : W} {x x' h : D} {V : Set D} {A B : Col}

theorem comp_dist_le (A B : Col) (P Q : D →L[ℝ] D) :
    dist (A.comp P) (B.comp Q) ≤ dist A B * ‖P‖ + ‖B‖ * dist P Q := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.comp P) _).trans ?_
  rw [← ContinuousLinearMap.sub_comp,← ContinuousLinearMap.comp_sub]
  exact add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _)

def readCol (S : Family) (e : ℝ) (n : ℕ) (x : D) :=
  fderiv ℝ (lifted S e n) (rescaled S e n x)

namespace FirstFamily
variable (q : FirstFamily p e c K S)
include q

theorem argument_uniform :
    TendstoUniformlyOn (rescaled S e) (rescaled S e pde) atTop (strip 1 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.times_uniform ε hε] with n hn x hx
  exact (rescale_distance (g := sectionTime S e n) (f := sectionTime S e pde)
    (x := x) (by rw [abs_of_nonneg hx.1.1]; exact hx.1.2)).trans_lt
    (hn _ (mem_ball_zero_iff.mpr hx.2))

theorem variation_uniform :
    TendstoUniformlyOn (fun n => fderiv ℝ (rescaled S e n))
      (fderiv ℝ (rescaled S e pde)) atTop (strip 1 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.times_uniform (ε/2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp q.d_times_uniform (ε/2) (half_pos hε)] with n hn hd x hx
  have hw := mem_ball_zero_iff.mpr hx.2
  refine (rescale_deriv_distance (x := x) (by rw [abs_of_nonneg hx.1.1]; exact hx.1.2)
    (q.smooth pde hx.2) (q.smooth n hx.2)).trans_lt ?_
  exact (add_lt_add (hn _ hw) (hd _ hw)).trans_eq (add_halves _)

theorem read_uniform : TendstoUniformlyOn (readCol S e) (readCol S e pde) atTop (strip 1 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp q.uniform_derivative (ε/2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.argument_uniform r hr,
    Metric.tendstoUniformlyOn_iff.mp q.uniform.2.2.1 (ε/2) (half_pos hε)] with n hn hd x hx
  have ha := q.rescaled_maps pde hx
  have hb := q.rescaled_maps n hx
  exact (dist_triangle _ (fderiv ℝ (lifted S e pde) (rescaled S e n x)) _).trans_lt
    ((add_lt_add (hu _ ha _ hb (hn _ hx)) (hd _ (q.large hb))).trans_eq (add_halves ε))

theorem phi_value :
    TendstoUniformlyOn (fun n => phi n (S.m e n)) (phi pde (S.m e pde)) atTop (strip 1 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hk := q.pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.argument_uniform (ε/2/K) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp q.uniform.2.1 (ε/2) (half_pos hε)] with n hn hd x hx
  have ha := q.rescaled_maps pde hx
  have hb := q.rescaled_maps n hx
  have h₀ : dist (phi pde (S.m e pde) x) (lifted S e pde (rescaled S e n x)) < ε/2 := by
    rw [dist_eq_norm]
    refine ((q.control pde).1 _ ha _ hb).2.trans_lt ?_
    rw [mul_comm,← dist_eq_norm]; exact (lt_div_iff₀ hk).mp (hn x hx)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₀ (hd _ (q.large hb))).trans_eq
    (add_halves ε))

theorem phi_derivative (n : ℕ) (hx : x ∈ strip 1 p.r) :
    fderiv ℝ (phi n (S.m e n)) x = readCol S e n x ∘L fderiv ℝ (rescaled S e n) x := by
  rw [phi_formula]
  exact fderiv_comp _ (((q.control n).2 _ (q.rescaled_maps n hx)).1.differentiableAt one_ne_zero)
    ((rescale_smooth (x := x) (q.smooth n hx.2)).differentiableAt one_ne_zero)

theorem phi_variation :
    TendstoUniformlyOn (fun n => fderiv ℝ (phi n (S.m e n)))
      (fderiv ℝ (phi pde (S.m e pde))) atTop (strip 1 p.r) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hk := q.pos
  have hc := q.cost_pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp q.read_uniform
    (ε/2/rescaleCost p e K c) (by positivity),Metric.tendstoUniformlyOn_iff.mp q.variation_uniform
      (ε/2/K) (by positivity)] with n hn hd x hx
  have ha : ‖fderiv ℝ (rescaled S e pde) x‖ ≤ rescaleCost p e K c :=
    ContinuousLinearMap.opNorm_le_bound _ hc.le fun v => (q.rescaled_variation pde hx v).2
  have hb : ‖readCol S e n x‖ ≤ K := ((q.control n).2 _ (q.rescaled_maps n hx)).2.2.1
  rw [q.phi_derivative _ hx,q.phi_derivative _ hx]
  refine (comp_dist_le _ _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add ?_ ?_) (add_halves ε))
  · exact (mul_le_mul_of_nonneg_left ha dist_nonneg).trans_lt ((lt_div_iff₀ hc).mp (hn x hx))
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hb dist_nonneg).trans_lt ((lt_div_iff₀ hk).mp (hd x hx))

theorem phi_uniform :
    UniformCharts (fun n => phi n (S.m e n)) (rescaleCost p e K c*K) (strip 1 p.r) :=
  uniformCharts_of_deriv (mul_pos q.cost_pos q.pos) q.phi_control q.phi_value q.phi_variation

end FirstFamily



theorem UniformCharts.increase {f : ℕ → Chart} (h : UniformCharts f K V) (hk : K ≤ L) :
    UniformCharts f L V := ⟨fun n => (h.1 n).mono hk (Subset.rfl),h.2⟩

theorem FirstFamily.fixed (q : FirstFamily p e c K S)
    (hu : ∀ n, let V := cylinder n (horizon p e) (2*p.r)
      Embedded n (S.m e n).ψ V ∧ BiLip K (S.m e n).ψ V) : FixedParameter p S e :=
  ⟨max K (rescaleCost p e K c*K),q.pos.trans_le (le_max_left _ _),
    q.phi_uniform.increase (le_max_right _ _),q.uniform.increase (le_max_left _ _),
    fun n => ⟨(hu n).1,(hu n).2.mono (le_max_left _ _) (Subset.rfl)⟩,
    q.times_uniform,q.d_times_uniform⟩

theorem StableCharts.fixed {Y : Family} {a' : ℝ}
    (q : StableCharts p l K b C M a T a' δ S)
    (he : e ∈ Ioc 0 S.ε₀) (hc : 0 < c)
    (hf : ∀ n, (Y.m e n).ψ = (S.m e n).ψ)
    (hp : ∀ n, LocalPassage p n e c (Y.m e n)) :
    FixedParameter p Y e := by
  obtain ⟨D,hD,hg,hu⟩ := q.uniform he
  have hh : lifted Y e = lifted S e := by ext1 n; rw [lifted,lifted,hf n]
  rw [← hh] at hg
  have hq : FirstFamily p e c D Y :=
    ⟨q.root.radius,q.root.sections.2.1,hc,hD,hg,hp⟩
  apply hq.fixed
  intro n
  rw [hf]
  exact hu n


end FoldManifolds
