module
public import Solution.Spectral.Reconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trilinear estimate for the cosine product
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- The three possible equalities for a nonzero cosine triple integral. -/
def Resonant (j k l : ℕ) : Prop := j+k = l ∨ j+l = k ∨ k+l = j

theorem resonant_swap (j k l : ℕ) : Resonant j k l ↔ Resonant k j l := by
  unfold Resonant
  omega

theorem resonant_flip (j k l : ℕ) : Resonant j k l ↔ Resonant j l k := by
  unfold Resonant
  omega

theorem resonant_iff (j k l : ℕ) : Resonant j k l ↔ j + k = l ∨ beat j k = l := by
  unfold Resonant beat
  omega

theorem sum_resonant_le_two (s : Finset ℕ) (j k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ l ∈ s, if Resonant j k l then a else 0) ≤ 2 * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ha
  have h : s.filter (Resonant j k) ⊆ {j+k, beat j k} := by
    intro l hl
    obtain ⟨_, hl⟩ := Finset.mem_filter.mp hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ((resonant_iff j k l).mp hl).imp Eq.symm Eq.symm
  have hc := Finset.card_le_card h
  have h' : (s.filter (Resonant j k)).card ≤ 2 := hc.trans (by
    by_cases e : j+k = beat j k <;> simp [e])
  exact_mod_cast h'

/-- With one frequency fixed, each row and each column has at most two terms. -/
theorem sum_resonant_pair (t r : Finset ℕ) (j : ℕ) (v z : X) :
    (∑ k ∈ t, ∑ l ∈ r, if Resonant j k l then |v k| * |z l| else 0)
      ≤ 2 * ‖v‖ * ‖z‖ := by
  let a := fun i : ℕ × ℕ => if Resonant j i.1 i.2 then |v i.1| else 0
  let b := fun i : ℕ × ℕ => if Resonant j i.1 i.2 then |z i.2| else 0
  have ha : (∑ i ∈ t ×ˢ r, a i ^ 2) ≤ 2 * ‖v‖^2 := by
    rw [Finset.sum_product]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sq_le v t) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    simpa [a, ite_pow] using sum_resonant_le_two r j k (sq_nonneg (v k))
  have hb : (∑ i ∈ t ×ˢ r, b i ^ 2) ≤ 2 * ‖z‖^2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sq_le z r) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    simp only [b, ite_pow, sq_abs, zero_pow (by decide : 2 ≠ 0)]
    simp_rw [resonant_flip j _ l]
    exact sum_resonant_le_two t j l (sq_nonneg (z l))
  have e : ∑ i ∈ t ×ˢ r, a i * b i =
      ∑ k ∈ t, ∑ l ∈ r, if Resonant j k l then |v k| * |z l| else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : Resonant j k l <;> simp [a,b,h]
  rw [← e]
  refine (le_of_sq_le_sq ?_ (by positivity))
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans ?_
  refine (mul_le_mul ha hb (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- A finite trilinear sum. Truncation sets can differ in all three slots. -/
def triSum (s t r : Finset ℕ) (a b c : ℕ → ℝ) : ℝ :=
  ∑ j ∈ s, ∑ k ∈ t, ∑ l ∈ r, if Resonant j k l then a j * b k * c l else 0

theorem triSum_swap (s t r : Finset ℕ) (a b c : ℕ → ℝ) :
    triSum s t r a b c = triSum t s r b a c := by
  unfold triSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [resonant_swap j k, mul_comm (a j) (b k)]

theorem triSum_flip (s t r : Finset ℕ) (a b c : ℕ → ℝ) :
    triSum s t r a b c = triSum s r t a c b := by
  unfold triSum
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [resonant_flip j k l, mul_right_comm (a j) (b k) (c l)]

theorem sum_abs_pair (s : Finset ℕ) (x y : X) :
    (∑ j ∈ s, |x j| * |y j|) ≤ ‖x‖ * ‖y‖ := by
  have hp : Real.HolderConjugate (2:ENNReal).toReal (2:ENNReal).toReal := by
    simpa using Real.HolderConjugate.two_two
  obtain ⟨h, h'⟩ := lp.tsum_mul_le_mul_norm hp x y
  simpa only [Real.norm_eq_abs] using
    (h.sum_le_tsum s (fun _ _ => by positivity)).trans h'

theorem triSum_le (s t r : Finset ℕ) (w x y z : X) :
    triSum s t r (fun j => |w j| * |x j|) (fun k => |y k|) (fun l => |z l|) ≤
      2 * ‖w‖ * ‖x‖ * ‖y‖ * ‖z‖ := by
  calc
    _ ≤ ∑ j ∈ s, (|w j| * |x j|) * (2 * ‖y‖ * ‖z‖) := by
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_resonant_pair t r j y z)
        (by positivity : 0 ≤ |w j| * |x j|))
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      by_cases h : Resonant j k l <;> simp [h, mul_assoc]
    _ ≤ (‖w‖ * ‖x‖) * (2 * ‖y‖ * ‖z‖) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_abs_pair s w x) (by positivity)
    _ = _ := by ring

variable (p : Data)

theorem q_le_four_mul_max {j k l : ℕ} (h : l ≤ j + k) :
    q p l ≤ 4 * max (q p j) (q p k) := by
  have hl : l ≤ 2 * max j k := by omega
  have h' : q p (max j k) = max (q p j) (q p k) := (q_mono p).map_max
  rw [← h']
  refine (q_mono p hl).trans ?_
  unfold q
  rw [μ_eq_mul_sq, μ_eq_mul_sq p (max j k)]
  push_cast
  linarith

/-- The loss is charged either to the multiplier or to the smaller of the two
observation frequencies. This avoids interpolation and includes both endpoints. -/
theorem weight_ratio_le {j k l : ℕ} (hkl : k ≤ l) (hl : l ≤ j + k)
    (hh : 1/2 < p.h) {i : ℝ} (hi : i ≤ p.h) :
    (q p j)^(-p.h/2) * ((q p l)^(i/2) / (q p k)^(i/2)) ≤
      (4:ℝ)^(p.h/2) * ((q p j)^(-p.h/2) + (q p k)^(-p.h/2)) := by
  have hj := q_pos p j
  have hk := q_pos p k
  have hl' := q_pos p l
  have ht := q_le_four_mul_max p hl
  have he : 1 ≤ q p l / q p k := (one_le_div hk).mpr (q_mono p hkl)
  rw [← Real.div_rpow hl'.le hk.le]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le he (show i/2 ≤ p.h/2 by linarith))
    (Real.rpow_pos_of_pos hj _).le).trans ?_
  rw [Real.div_rpow hl'.le hk.le]
  have hb := Real.rpow_le_rpow hl'.le ht (show 0 ≤ p.h/2 by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
  have hj' := Real.rpow_pos_of_pos hj (p.h/2)
  have hk' := Real.rpow_pos_of_pos hk (p.h/2)
  rw [neg_div, Real.rpow_neg hj.le, Real.rpow_neg hk.le]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hk'.le)
    (inv_nonneg.mpr hj'.le)).trans ?_
  rcases le_total (q p j) (q p k) with h|h
  · rw [max_eq_right h, mul_div_cancel_right₀ _ hk'.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [max_eq_left h]
    calc
      _ = (4:ℝ)^(p.h/2) * ((q p k)^(p.h/2))⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem tri_weight_le (hh : 1/2 < p.h) (hL : 0 < p.L)
    {i : ℝ} (hi : i ∈ Icc (-p.h) p.h) {j k l : ℕ} (h : Resonant j k l) :
    (q p j)^(-p.h/2) * ((q p l)^(i/2) / (q p k)^(i/2)) ≤
      (4:ℝ)^(p.h/2) * (|weights p j| + |weights p k| + |weights p l|) := by
  simp only [weights_apply p hh hL, abs_of_pos (Real.rpow_pos_of_pos (q_pos p _) _)]
  unfold Resonant at h
  rcases le_total k l with hkl|hlk
  · refine (weight_ratio_le p hkl (j := j) (by omega) hh hi.2).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Real.rpow_pos_of_pos (q_pos _ _) _).le) (by positivity)
  · have hni : -i ≤ p.h := neg_le.mp hi.1
    have hw := weight_ratio_le p hlk (j := j) (by omega) hh hni
    refine le_trans ?_ (hw.trans ?_)
    · simp only [neg_div, Real.rpow_neg (q_pos p _).le, inv_div_inv]
      exact le_rfl
    · exact mul_le_mul_of_nonneg_left (add_le_add_left
        (le_add_of_nonneg_right (Real.rpow_pos_of_pos (q_pos p k) _).le) _) (by positivity)

end FoldManifolds

