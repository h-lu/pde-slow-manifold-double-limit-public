module
public import Solution.Alignment.All
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All orders, all ranks and arbitrary matching levels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}

theorem Flight.point (h : Flight z a r D₀ ι e n Y t u) (hv : v ∈ Icc 0 t) : ‖Y v‖ ≤ 2*q.b := by
  have hh := fieldRegion_box (h.region _ (Icc_subset_Icc_right h.exit.2.le hv))
  exact (pair_norm_le _).trans ((add_le_add (hh.fst_bound q.domain.alg.1)
    (hh.snd_bound q.domain.alg.1)).trans_eq (two_mul _).symm)

theorem Flight.initial_negative (h : Flight z a r D₀ ι e n Y t u)
    (hD : D₀ < -ub p) (hv : v ∈ Icc 0 (8*a/e)) : aMean (Y v) < 0 := by
  have hh := (aMean_difference _ _).trans (h.first_band _ hv)
  change |aMean (Y v)-aMean (rootState p)| ≤ D₀ at hh
  rw [aMean_root] at hh
  linarith only [hD,(abs_le.mp hh).2]

theorem Flight.hit_late (h : Flight z a r D₀ ι e n Y t u) (hD : D₀ < -ub p)
    (hv : v ∈ Icc 0 t) (hx : 0 ≤ aMean (Y v)) : 4*a/e ≤ v := by
  by_contra! hh
  exact (h.initial_negative hD ⟨hv.1,hh.le.trans
    (div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le)⟩).not_ge hx

theorem Flight.hit_unique (h : Flight z a r D₀ ι e n Y t u) (hD : D₀ < -ub p)
    (hv : v ∈ Icc 0 t) (hv' : v' ∈ Icc 0 t) (hx : 0 ≤ aMean (Y v))
    (he : aMean (Y v) = aMean (Y v')) : v = v' := by
  have hi : 3*a/e ≤ 4*a/e := div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le
  exact h.rise.change.mono.injOn
    ⟨hi.trans (h.hit_late hD hv hx),hv.2.trans h.exit.2.le⟩
    ⟨hi.trans (h.hit_late hD hv' (hx.trans_eq he)),hv'.2.trans h.exit.2.le⟩ he

theorem FlightPair.level (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (M₀ : MatchScale z a r D₀ ι c P₀' N H) (he : e ≤ D₀) (hc : CloseInputs z a r c H Δ)
    (hD : D₀ < -ub p) (hv : v ∈ Icc 0 t) (hv' : v' ∈ Icc 0 t')
    (ha : 0 ≤ aMean (Y v)) (hh : aMean (Y v) = aMean (Z v')) :
    ‖obs p s (Y v-Z v')‖ ≤ alignGain z c H P₀' N*Δ ∧ |e*(v'-v)| ≤ offsetGain z c H*Δ := by
  obtain ⟨φ,hφ⟩ := h.matches M₀ he hc
  have h₁ := show v ∈ Icc (4*a/e) t from ⟨h.first.hit_late hD hv ha,hv.2⟩
  have hi := h.second.hit_unique hD hv' (hφ.change.maps hv) (ha.trans_eq hh)
    (hh.symm.trans (hφ.mean _ h₁))
  rw [hi]; exact ⟨hφ.distance _ hv,hφ.slip _ h₁⟩

theorem FlightPair.ordered_near (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (M₀ : MatchScale z a r D₀ ι c P₀' N H) (he : e ≤ D₀) (hc : CloseInputs z a r c H Δ) :
    ordered p s (timedArc Y t) (timedArc Z t') ≤ alignGain z c H P₀' N*Δ := by
  obtain ⟨φ,hφ⟩ := h.matches M₀ he hc
  exact hφ.change.ordered h.first.exit.1 h.second.exit.1 (fun v hv => by
    rw [← obs_sub _ h.pair.order.2]
    exact hφ.distance _ hv)

theorem timed_mem {x : unitInterval} (ht : 0 ≤ t) : x.val*t ∈ Icc 0 t :=
  ⟨mul_nonneg x.2.1 ht,mul_le_of_le_one_left ht x.2.2⟩

theorem MatchScale.ordered_bound (M₀ : MatchScale z a r D₀ ι c P₀' N H) :
    ∃ B > 0, ∀ {e : ℝ} {n m : ℕ} {Y Z : Path} {t u t' u' s Δ : ℝ},
      FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ → e ≤ D₀ → 0 < Δ →
      ordered p s (timedArc Y t) (timedArc Z t') ≤ B*Δ := by
  obtain ⟨R,hR,hr⟩ := M₀.local_bound
  refine ⟨max (alignGain z c H P₀' N) (4*q.b/R),
    (one_pos.trans_le M₀.gains.2.2.2).trans_le (le_max_left _ _),?_⟩
  intro e n m Y Z t u t' u' s Δ h he hΔ
  rcases le_total Δ R with hh|hh
  · exact (h.ordered_near M₀ he (hr _ ⟨hΔ,hh⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ.le)
  refine ordered_le_id fun x => ?_
  rw [← obs_sub _ h.pair.order.2]
  refine (norm_obs_le _ h.pair.order.2 _).trans ((norm_sub_le _ _).trans ?_)
  have hi := h.first.point (timed_mem (x := x) h.first.exit.1.le)
  have hj := h.second.point (timed_mem (x := x) h.second.exit.1.le)
  exact (add_le_add hi hj).trans ((show 2*q.b+2*q.b ≤ 4*q.b/R*R by
    rw [div_mul_cancel₀ _ hR.ne']; linarith).trans (mul_le_mul (le_max_right _ _) hh hR.le
      ((zero_le_one.trans M₀.gains.2.2.2).trans (le_max_left _ _))))

end FoldManifolds

