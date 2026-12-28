module
public import Solution.Relative.Barrier
public import Solution.Relative.Variation
public import Solution.Tangent.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite moments and their lower bounds from terminal frequency restrictions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {r₀ l₀ H₀ H₁ a₀ b₀ : ℝ} {i I J' : ℕ}

theorem retained.mass_eq (hr : retained n v) (hn : 0 < n) (hm : n ≤ m) :
    mass m v = ‖v‖^2 := by
  rw [← (hasSum_energy v).tsum_eq,tsum_eq_sum (s := Finset.range m)]
  · rfl
  intro j hj
  have hi := hm.trans (le_of_not_gt (mt Finset.mem_range.mpr hj))
  simp [rowEnergy,coord_eq_zero_of_P hn hr.1 hi,coord_eq_zero_of_P hn hr.2 hi]

theorem retained.moment_eq (hr : retained n v) (p : Data) (e : ℝ) (hn : 0 < n)
    (hm : n ≤ m) : moment p e m v = moment p e n v := by
  refine (Finset.sum_subset (Finset.range_mono hm) ?_).symm
  intro j _ hj
  have hi := le_of_not_gt (mt Finset.mem_range.mpr hj)
  simp [rowMoment,coord_eq_zero_of_P hn hr.1 hi,coord_eq_zero_of_P hn hr.2 hi]

def FinalRows (i j : ℕ) (v : E) :=
  (∀ k < i, v.fst k = 0) ∧ ∀ k < j, v.snd k = 0

theorem FinalRows.large (h : FinalRows i j v) (hr : retained n v) (hn : 0 < n) (he : 0 ≤ e)
    (hf : H ≤ μ p i) (hs : H ≤ e*μ p j) :
    H*‖v‖^2 ≤ moment p e n v := by
  rw [← hr.mass_eq hn le_rfl,mass,moment,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [rowEnergy,rowMoment,mul_add]
  apply add_le_add
  · rcases lt_or_ge k i with hk|hk
    · simp [h.1 k hk]
    exact mul_le_mul_of_nonneg_right (hf.trans (μ_mono p hk)) (sq_nonneg _)
  rcases lt_or_ge k j with hk|hk
  · simp [h.2 k hk]
  exact mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left (μ_mono p hk) he))
    (sq_nonneg _)

theorem Evolution.earlier_moment (hy : Evolution p n e τ t Y F)
    (hn : 0 < n) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hf : ∀ s ∈ Icc τ t, ‖F s‖^2 ≤ K*‖Y s‖^2)
    (hh : H+K*(t-τ) < H₀) (hu : H₀*‖Y t‖^2 ≤ moment p e n (Y t))
    (ht : 0 < ‖Y t‖) (hs : s ∈ Icc τ t) : H*‖Y s‖^2 ≤ moment p e n (Y s) := by
  by_contra! hc
  have hm := hy.2.2.2.1 _ hs
  have hi : ∀ᶠ m in atTop, moment p e m (Y s) ≤ H * mass m (Y s) := by
    filter_upwards [eventually_ge_atTop n] with m hmn
    rw [hm.mass_eq hn hmn,hm.moment_eq p e hn hmn]
    exact hc.le
  have hr := hy.restrict hs.1 hs.2 le_rfl
  have hz := hr.moment_bound he (fun r hh => hf _ (Icc_subset_Icc_left hs.1 hh))
    hi (right_mem_Icc.mpr hs.2) n
  have hv : H+K*(t-s) < H₀ := lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 _) hK) _) hh
  exact (not_le.mpr (mul_lt_mul_of_pos_right hv (by positivity : 0 < ‖Y t‖^2))) (hu.trans hz)

end FoldManifolds

