module
public import Solution.Limits.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hausdorff tests and the two iterated set limits
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {s c : ℝ} {V Z U₀ : Set E}

theorem healthy.obs_image (hs : s ≤ p.h) (h : healthy V) : healthy (obs p s '' V) :=
  ⟨h.1.image _, (obs_lipschitz p hs).isBounded_image h.2⟩

theorem healthy.finite_distance (h : healthy V) (h' : healthy Z) :
    hausdorffEDist V Z ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded h.1 h'.1 h.2 h'.2

theorem hd_nonneg (p : Data) (s : ℝ) (V Z : Set E) : 0 ≤ hd p s V Z :=
  hausdorffDist_nonneg

theorem hd_comm (p : Data) (s : ℝ) (V Z : Set E) : hd p s V Z = hd p s Z V :=
  hausdorffDist_comm

theorem hd_triangle (hs : s ≤ p.h) (h : healthy V) (h' : healthy U₀) (Z : Set E) :
    hd p s V Z ≤ hd p s V U₀ + hd p s U₀ Z :=
  hausdorffDist_triangle ((h.obs_image hs).finite_distance (h'.obs_image hs))

theorem hd_lower (hs : s ≤ p.h) (h : healthy V) (h' : healthy Z)
    {z : E} (hz : z ∈ Z) (hl : ∀ v ∈ V, c ≤ ‖obs p s v - obs p s z‖) :
    c ≤ hd p s V Z := by
  rw [hd_comm]
  have hv := h.obs_image hs
  refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (mem_image_of_mem _ hz)
    ((h'.obs_image hs).finite_distance hv))
  rw [le_infDist hv.1]
  rintro _ ⟨v,hv',rfl⟩
  rw [dist_comm, dist_eq_norm]
  exact hl _ hv'

theorem hd_upper (hc : 0 ≤ c)
    (hf : ∀ v ∈ V, ∃ z ∈ Z, ‖obs p s v - obs p s z‖ ≤ c)
    (hg : ∀ z ∈ Z, ∃ v ∈ V, ‖obs p s v - obs p s z‖ ≤ c) :
    hd p s V Z ≤ c := by
  apply hausdorffDist_le_of_mem_dist hc
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨z,hz,h⟩ := hf v hv
    exact ⟨_,mem_image_of_mem _ hz,by rw [dist_eq_norm]; exact h⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,h⟩ := hg z hz
    exact ⟨_,mem_image_of_mem _ hv,by rw [dist_comm,dist_eq_norm]; exact h⟩

theorem totalError_points (p : Data) (S : Family) (s e : ℝ) (n : ℕ) {i : Comparison}
    (hi : i ≠ .arcs) :
    totalError p S s e n i =
      hd p s (points p n (S.m e n) i) (singularSet p pde (S.crit pde)) := by
  cases i <;> first | rfl | contradiction

theorem rankError_points (p : Data) (S : Family) (s e : ℝ) (n : ℕ) {i : Comparison}
    (hi : i ≠ .arcs) :
    rankError p S s e n i =
      hd p s (points p n (S.m e n) i) (points p pde (S.m e pde) i) := by
  cases i <;> first | rfl | contradiction

/-- Transfer the sharp rank bound to the singular families by first sending ε
to zero at fixed finite rank. In particular no uniform fixed-rank modulus is needed. -/
theorem Rates.singular_limit {S : Family} (hh : 1/2 < p.h) (hS : 0 < S.ε₀)
    (hs : s < p.h) (h : Rates p S s) {i : Comparison} (hi : i ≠ .arcs)
    (h₁ : ∀ n, healthy (singularSet p n (S.crit n)))
    (h₂ : ∀ n, ∀ e ∈ Ioc 0 S.ε₀, healthy (points p n (S.m e n) i))
    (h₃ : ∀ n : ℕ, 0 < n → Tendsto (fun e =>
      hd p s (points p n (S.m e n) i) (singularSet p n (S.crit n))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => hd p s (singularSet p n (S.crit n))
      (singularSet p pde (S.crit pde))) atTop (𝓝 0) := by
  obtain ⟨_,_,C,_,hr⟩ := h
  refine squeeze_zero' (Eventually.of_forall fun n => hd_nonneg _ _ _ _) ?_
    (show Tendsto (fun n => C*rankRate p s n) atTop (𝓝 0) by
      simpa using (tendsto_rankRate hs).const_mul C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht := (h₃ n hn).add (((tendsto_delay hh).add_const (rankRate p s n)).const_mul C)
  rw [zero_add,zero_add] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [small_parameters hS] with e he
  have hu := ((hr _ he i).1 n hn).2.2
  rw [totalError_points _ _ _ _ _ hi] at hu
  refine (hd_triangle hs.le (h₁ n) (h₂ n e he) _).trans ?_
  rw [hd_comm p s (singularSet _ n _)]
  exact add_le_add le_rfl hu

theorem Rates.set_limits {S : Family} (hh : 1/2 < p.h) (hS : 0 < S.ε₀)
    (h : Rates p S s) (h₁ : ∀ n, healthy (singularSet p n (S.crit n)))
    (h₂ : ∀ i, i ≠ Comparison.arcs → ∀ n, ∀ e ∈ Ioc 0 S.ε₀, healthy (points p n (S.m e n) i))
    (h₃ : ∀ i, i ≠ Comparison.arcs → ∀ n : ℕ, 0 < n →
      Tendsto (fun e => hd p s (points p n (S.m e n) i) (singularSet p n (S.crit n)))
        (𝓝[>] 0) (𝓝 0)) : SetLimits p S s := by
  intro i hi
  exact ⟨h₃ i hi, fun hs => ⟨fun _ he => h.fixed_parameter hs he i,
    h.pde_limit hh hS hs i,h.singular_limit hh hS hs hi h₁ (h₂ i hi) (h₃ i hi),
    h.joint_limit hh hS hs i⟩⟩

end FoldManifolds

