module
public import Solution.Limits.Omitted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp finite-rank estimates at the strong observation order
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {S : Family} {e c C K : ℝ} {n : ℕ} {m : Frame} {k : Critical}
  {A : ℝ → ℝ} {x : D} {V Z : Set E}

theorem Prescription.mean (h : Prescription p n e m x) :
    bMean (m.ψ x) = clock p e x.fst := by
  have he := h.2.1.2
  change ((m.ψ x).snd - flat (clock p e x.fst)) 0 = 0 at he
  simpa [bMean,sub_eq_zero] using he

theorem clock_bound {t : ℝ} (hb : 0 < p.b) (he : 0 < e) (ht : t ∈ Icc 0 (horizon p e)) :
    |clock p e t| ≤ 2*p.b := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*e)).mp ht.2
  rw [clock,abs_le]
  constructor <;> linarith [mul_nonneg he.le ht.1]

theorem norm_by_mean (u : X) : ‖u‖ ≤ |u 0| + ‖Q u‖ := by
  have he : u = flat (u 0) + Q u := by simp [Q,P_one]
  exact le_trans (congrArg norm he).le ((norm_add_le _ _).trans (by rw [norm_flat]))

theorem LocalPassage.size (h : LocalPassage p n e c m) (hc : Construction p n e A k m)
    (hb : 0 < p.b) (he : 0 < e) (hr : 0 < p.r) :
    ∀ y ∈ manifold p n m, ‖y‖ ≤ 2*p.d + 2*p.b := by
  rintro _ ⟨x,hx,rfl⟩
  have ht := h.subset_cylinder hr hx
  have hm : (m.ψ x).snd 0 = clock p e x.fst := (hc.2 _ ht).mean
  obtain ⟨h₁,h₂,_⟩ := h.2.2.2.2 x hx
  refine (pair_norm_le _).trans ?_
  have hv := norm_by_mean (m.ψ x).snd
  rw [hm] at hv
  linarith [clock_bound hb he ht.1]

theorem strong_observation (p : Data) (u : E) : obs p p.h u = u := by
  simp [obs,pt]
  rfl

theorem bounded_hd_strong (hK : 0 < K) (hv : V.Nonempty) (hz : Z.Nonempty)
    (hV : ∀ x ∈ V, ‖x‖ ≤ K) (hZ : ∀ x ∈ Z, ‖x‖ ≤ K) :
    hd p p.h V Z ≤ 2*K := by
  have h₀ : ∀ x ∈ V, ∀ z ∈ Z, ‖obs p p.h x - obs p p.h z‖ ≤ 2*K := by
    intro x hx z hz
    rw [strong_observation,strong_observation,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hV x hx) (hZ z hz))
  obtain ⟨u,hu⟩ := hv
  obtain ⟨z,hz⟩ := hz
  exact hd_upper (by positivity) (fun x hx => ⟨z,hz,h₀ x hx z hz⟩) (fun x hx => ⟨u,hu,h₀ u hu x hx⟩)

theorem bounded_matched_strong {f g : W → Arc} (hK : 0 < K)
    (hV : ∀ x ∈ unionArcs p n f, ‖x‖ ≤ K)
    (hZ : ∀ x ∈ unionArcs p pde g, ‖x‖ ≤ K) :
    matched p p.h n f g ≤ 2*K := by
  refine matched_le (by positivity) (fun w hw => ordered_le_id ?_)
  intro t
  rw [strong_observation,strong_observation,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (hV _ (unionArcs_mem (clip_mem_ballN n hw) t))
    (hZ _ (unionArcs_mem ⟨clip_pde w,hw⟩ t)))

theorem strong_upper (hr : 0 < p.r) (hK : 0 < K)
    (hV : ∀ j, reached p j (S.m e j) ⊆ manifold p j (S.m e j) ∧
      ∀ x ∈ manifold p j (S.m e j), ‖x‖ ≤ K)
    (hZ : ∀ x ∈ singularSet p pde (S.crit pde), ‖x‖ ≤ K) (i : Comparison) :
    rankError p S p.h e n i ≤ 2*K ∧ totalError p S p.h e n i ≤ 2*K := by
  have hm : ∀ j, (reached p j (S.m e j)).Nonempty := fun j => unionArcs_nonempty hr j _
  have hv : ∀ j, (manifold p j (S.m e j)).Nonempty := fun j => (hm j).mono (hV j).1
  have hz : (singularSet p pde (S.crit pde)).Nonempty := unionArcs_nonempty hr _ _
  have hu : ∀ j, ∀ x ∈ reached p j (S.m e j), ‖x‖ ≤ K := fun j x hx => (hV j).2 x ((hV j).1 hx)
  cases i with
  | whole =>
    exact ⟨bounded_hd_strong hK (hv _) (hv _) (hV _).2 (hV _).2,
      bounded_hd_strong hK (hv _) hz (hV _).2 hZ⟩
  | fromEntry =>
    exact ⟨bounded_hd_strong hK (hm _) (hm _) (hu _) (hu _),
      bounded_hd_strong hK (hm _) hz (hu _) hZ⟩
  | arcs => exact ⟨bounded_matched_strong hK (hu n) (hu pde),bounded_matched_strong hK (hu n) hZ⟩

theorem PartA.strong_finite (h : PartA p S) (hh : 1/2 < p.h) (hb : 0 < p.b) (hr : 0 < p.r) :
    ∃ c > 0, ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ i, ∀ n : ℕ, 0 < n →
      Sharp c C (rankError p S p.h e n i) (rankRate p p.h n) ∧
      Sharp c C (totalError p S p.h e n i) (delay p e + rankRate p p.h n) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (h.1.1.healthy hb hr pde).2
  let K := max 1 (max (2*p.d+2*p.b) C)
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hc := omissionConstant_pos hr p.h
  refine ⟨omissionConstant p p.h / 2,half_pos hc,2*K,by positivity,fun e he i n hn => ?_⟩
  have hdual := h.rank_lower hb hr le_rfl he hn i
  have hupper : rankError p S p.h e n i ≤ 2*K ∧ totalError p S p.h e n i ≤ 2*K := by
    apply strong_upper hr hk _ (fun x hx => (hC x hx).trans ((le_max_right _ _).trans
      (le_max_right _ _))) i
    obtain ⟨_,_,_,_,hL⟩ := h.2.2.2.1
    obtain ⟨_,_,h₁⟩ := h.1.2.2
    intro j
    have hp := (hL _ he j).1
    exact ⟨hp.2.2.1,fun y hy => (hp.size (((h₁ e he).2 j).2) hb he.1 hr y hy).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩
  have he' : e ≤ 1 := he.2.trans (by linarith [h.1.1.2.1.2])
  have hd : delay p e ≤ 1 := Real.rpow_le_one he.1.le he' (exponent_pos hh).le
  have hd' := delay_nonneg p he.1.le
  rw [rankRate_top] at hdual ⊢
  unfold Sharp
  refine ⟨⟨by linarith [hdual.1],by simpa using hupper.1⟩,?_,?_⟩
  · linarith [hdual.2,mul_le_mul_of_nonneg_left hd hc.le]
  · linarith [hupper.2,mul_nonneg hk.le hd']

end FoldManifolds
