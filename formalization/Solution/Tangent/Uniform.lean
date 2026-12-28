module
public import Solution.Tangent.Rank
public import Solution.Tangent.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform continuity on time strips by finite-rank approximation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {n : ℕ} {t r R K : ℝ} {f : Chart} {x : D}

/-- All active coordinates over a bounded time strip lie in a compact subset of the larger strip. -/
theorem active_compact (hn : 0 < n) (hr : r < R) (t : ℝ) :
    ∃ Q₀ : Set D, IsCompact Q₀ ∧ Q₀ ⊆ strip t R ∧ MapsTo (activeCL n) (strip t r) Q₀ := by
  let V := (activeCL n).toLinearMap.range
  have : FiniteDimensional ℝ V := active_range_finite hn
  have : ProperSpace V := FiniteDimensional.proper_real V
  let F := {x : D | x.fst ∈ Icc 0 t ∧ ‖x.snd‖ ≤ r}
  have hF : IsClosed F := (isClosed_Icc.preimage timeCL.continuous).inter
    (isClosed_le labelCL.continuous.norm continuous_const)
  let B := closedBall (0:V) (t + r)
  have hc : IsCompact ((Subtype.val '' B) ∩ F) :=
    ((isCompact_closedBall (0 : V) (t+r)).image continuous_subtype_val).inter_right hF
  refine ⟨_,hc,fun _ hx => ⟨hx.2.1,hx.2.2.trans_lt hr⟩,?_⟩
  intro x hx
  have hx' : ‖clip n x.snd‖ < r := (norm_clip_le _ _).trans_lt hx.2
  refine ⟨⟨⟨_,(activeCL n).toLinearMap.mem_range_self x⟩,?_,rfl⟩,?_⟩
  · rw [mem_closedBall_zero_iff]
    change ‖activeCL n x‖ ≤ _
    change ‖par x.fst 0 + par 0 (clip n x.snd)‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [time_norm,abs_of_nonneg hx.1.1, par_norm]
    exact add_le_add hx.1.2 hx'.le
  · rw [active_apply]
    exact ⟨hx.1,hx'.le⟩

theorem base_deriv_project (h : DifferentiableAt ℝ (base n f) (activeCL n x)) :
    fderiv ℝ (base n f) (activeCL n x) = fderiv ℝ (base n f) x := by
  have he : base n f ∘ activeCL n = base n f := by funext y; simp [base]
  have hd := h.hasFDerivAt.comp x (activeCL n).hasFDerivAt
  rw [he] at hd
  rw [hd.fderiv]
  ext v : 1
  exact (base_deriv_active h (by simp) v).symm

theorem Controlled.uniform_deriv (h : Controlled K (lift n f) (strip t R))
    (hn : 0 < n) (hr : r < R) :
    UniformContinuousOn (fderiv ℝ (lift n f)) (strip t r) := by
  obtain ⟨Q₀,hc,hQ,ha⟩ := active_compact hn hr t
  have hu := hc.uniformContinuousOn_of_continuous (f := fderiv ℝ (lift n f))
    (fun y hy => ((h.2 y (hQ hy)).1.continuousAt_fderiv one_ne_zero).continuousWithinAt)
  refine (hu.comp (activeCL n).uniformContinuous.uniformContinuousOn ha).congr ?_
  intro y hy
  have h₁ := base_diff_of_lift ((h.2 _ (hQ (ha hy))).1.differentiableAt one_ne_zero)
  have h₂ := base_diff_of_lift ((h.2 y ⟨hy.1,hy.2.trans hr⟩).1.differentiableAt one_ne_zero)
  rw [Function.comp_apply,lift_deriv h₁,lift_deriv h₂,base_deriv_project h₁]

theorem UniformCharts.uniform_deriv {g : ℕ → Chart}
    (h : UniformCharts (fun k => lift k (g k)) K (strip t R)) (hr : r < R) :
    UniformContinuousOn (fderiv ℝ (lift pde (g pde))) (strip t r) := by
  have hl : strip t r ⊆ strip t R := fun _ hx => ⟨hx.1,hx.2.trans hr⟩
  exact (h.2.2.1.mono hl).uniformContinuousOn
    (((eventually_gt_atTop 0).mono fun k hk => (h.1 k).uniform_deriv hk hr).frequently)

theorem Split.absolute_perturbation {A B : Col} {δ : ℝ} (h : Split A) (h' : Split B)
    (hK : 0 < K) (hA : ‖dagger A‖ ≤ K) (hB : ‖dagger B‖ ≤ K)
    (hd : 0 ≤ δ) (he : ‖A-B‖ ≤ δ) :
    ‖proj A - proj B‖ ≤ δ*K ∧ ‖dagger A - dagger B‖ ≤ 2*(δ*K)*K := by
  have h₁ (v : D) : ‖A v - B v‖ ≤ δ * ‖v‖ := (A-B).le_of_opNorm_le he v
  have h₂ (v : D) : ‖A v - B v‖ ≤ δ*K*‖B v‖ := by
    rw [mul_assoc]
    exact (h₁ v).trans (mul_le_mul_of_nonneg_left
      (by simpa [h'.left v] using (dagger B).le_of_opNorm_le hB (B v)) hd)
  have h₃ := h.gap_bound h' (mul_nonneg hd hK.le) (fun v => by
    rw [mul_assoc]
    exact (h₁ v).trans (mul_le_mul_of_nonneg_left
      (by simpa [h.left v] using (dagger A).le_of_opNorm_le hA (A v)) hd)) h₂
  refine ⟨h₃,ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  have hi : (dagger A - dagger B) w = dagger A
      ((proj A-proj B) w - (A (dagger B w) - B (dagger B w))) := by
    rw [sub_apply,sub_apply]
    change _ = dagger A (_ - proj B w - (_ - proj B w))
    rw [sub_sub_sub_cancel_right,map_sub,h.left]
    exact congrArg (· - dagger B w) (h.left _).symm
  rw [hi]
  refine ((dagger A).le_of_opNorm_le hA _).trans ?_
  calc
    _ ≤ K*(δ*K*‖w‖+δ*K*‖w‖) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((proj A - proj B).le_of_opNorm_le h₃ w)
        ((h₂ _).trans (mul_le_mul_of_nonneg_left (h'.proj_le w) (by positivity))))) hK.le
    _ = _ := by ring


theorem Split.perturbation {A B : Col} {δ : ℝ} (h : Split A) (h' : Split B)
    (hK : 0 < K) (hA : ‖dagger A‖ ≤ K) (hB : ‖dagger B‖ ≤ K)
    (he : ‖A-B‖ < δ / (2*(K+1)^2)) :
    ‖proj A - proj B‖ < δ ∧ ‖dagger A - dagger B‖ < δ := by
  obtain ⟨hp,hi⟩ := h.absolute_perturbation h' hK hA hB (norm_nonneg _) le_rfl
  rw [lt_div_iff₀ (by positivity)] at he
  refine ⟨hp.trans_lt (lt_of_le_of_lt ?_ he), hi.trans_lt (lt_of_le_of_lt ?_ he)⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
  · rw [show 2*(‖A-B‖*K)*K = ‖A-B‖*(2*K^2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)

theorem uniformCharts_of_deriv {g : ℕ → Chart} {V : Set D} (hk : 0 < K)
    (hc : ∀ n, Controlled K (g n) V) (h : TendstoUniformlyOn g (g pde) atTop V)
    (hd : TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ (g pde)) atTop V) :
    UniformCharts g K V := by
  have he (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ x ∈ V,
        dist (proj (fderiv ℝ (g pde) x)) (proj (fderiv ℝ (g n) x)) < δ ∧
        dist (dagger (fderiv ℝ (g pde) x)) (dagger (fderiv ℝ (g n) x)) < δ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd (δ / (2*(K+1)^2)) (by positivity)]
      with n hn x hx
    rw [dist_eq_norm,dist_eq_norm]
    obtain ⟨_,ha,_,hA⟩ := (hc pde).2 _ hx
    obtain ⟨_,hb,_,hB⟩ := (hc n).2 _ hx
    exact ha.perturbation hb hk hA hB (by rw [← dist_eq_norm]; exact hn x hx)
  exact ⟨hc,h,hd,Metric.tendstoUniformlyOn_iff.mpr fun δ hδ =>
    (he δ hδ).mono fun _ hn x hx => (hn x hx).2,
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ =>
    (he δ hδ).mono fun _ hn x hx => (hn x hx).1⟩


end FoldManifolds
