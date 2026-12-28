module
public import Solution.Composition.FirstOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-independent finite estimates up to one derivative
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S : Finset ℕ} {F : Scalar} {b C e s : ℝ} {l : ℕ}
  {u v : ℕ → ℝ}

def sumEnergy (p : Data) (s : ℝ) (S : Finset ℕ) (u v : ℕ → ℝ) :=
  ∑ j ∈ S, (q p j)^s * inputSq u v j

theorem sumEnergy_nonneg (p : Data) (s : ℝ) (S : Finset ℕ) (u v : ℕ → ℝ) :
    0 ≤ sumEnergy p s S u v := Finset.sum_nonneg fun j _ =>
  mul_nonneg (Real.rpow_pos_of_pos (q_pos p j) _).le (inputSq_nonneg _ _ _)

theorem power_comparison (hL : 0 < p.L) (hs : s ∈ Ioc 0 1)
    (S T : Finset ℕ) (x y : ℕ → ℝ) {D : ℝ}
    (hxy : ∀ n, ∑ j ∈ S, min (q p j) (q p n) * x j ≤
      D * (1 + ∑ j ∈ T, min (q p j) (q p n) * y j)) :
    ∑ j ∈ S, q p j ^ s * x j ≤ D * (1 + ∑ j ∈ T, q p j ^ s * y j) := by
  let r := insert 0 (S ∪ T)
  let z := fun j => (if j ∈ S then x j else 0) -
    D*((if j = 0 then 1 else 0) + (if j ∈ T then y j else 0))
  have h (w : ℕ → ℝ) (hw : w 0 = 1) :
      ∑ j ∈ r, w j*z j = (∑ j ∈ S, w j*x j) - D*(1 + ∑ j ∈ T, w j*y j) := by
    have he (A : Finset ℕ) (ha : A ⊆ r) (a : ℕ → ℝ) :
        ∑ j ∈ r, w j*(if j ∈ A then a j else 0) = ∑ j ∈ A, w j*a j := by
      have ht : r.filter (· ∈ A) = A := by ext j; simp [and_iff_right_of_imp (ha (x := j))]
      simp only [mul_ite,mul_zero,← Finset.sum_filter,ht]
    have h₀ : ∑ j ∈ r, w j*(if j = 0 then (1:ℝ) else 0) = 1 := by simp [r,hw]
    have hS : S ⊆ r := by intro j hj; simp [r,hj]
    have hT : T ⊆ r := by intro j hj; simp [r,hj]
    simp only [z,mul_sub,mul_left_comm (w _) D,mul_add,Finset.sum_sub_distrib]
    rw [he S hS x,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₀,he T hT y]
  rw [← sub_nonpos,← h (fun j => q p j^s) (by simp)]
  apply min_weight_power (q_strict hL) (q_pos p) hs
  intro n
  rw [h (fun j => min (q p j) (q p n)) (by rw [q_zero,min_eq_left (one_le_q p n)])]
  exact sub_nonpos.mpr (hxy n)

theorem min_energy_bound (p : Data) (S : Finset ℕ) (n : ℕ) (u v : ℕ → ℝ) :
    let T := S.filter (· ≤ n)
    (∑ j ∈ T, μ p j * inputSq u v j) + q p n*(∑ j ∈ S \ T, inputSq u v j) ≤
      ∑ j ∈ S, min (q p j) (q p n) * inputSq u v j := by
  intro T
  have hm := (q_mono p)
  rw [← Finset.sum_sdiff (show T ⊆ S from Finset.filter_subset _ _), add_comm, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun j hj => ?_
    rw [min_eq_right (hm (show n ≤ j by
      have hh := Finset.mem_sdiff.mp hj
      exact (lt_of_not_ge fun h => hh.2 (Finset.mem_filter.mpr ⟨hh.1,h⟩)).le))]
  · refine Finset.sum_le_sum fun j hj => ?_
    rw [min_eq_left (hm (Finset.mem_filter.mp hj).2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (inputSq_nonneg _ _ _)

theorem min_mode_comparison (p : Data) (r : Finset ℕ) (n : ℕ) (x y : ℕ → ℝ) :
    ∑ j ∈ r, min (q p j) (q p n) * x j^2 ≤
      2 * ((∑ j ∈ r, q p j * y j^2) + q p n * ∑ j ∈ r, (x j - y j)^2) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have ht := lt_min (q_pos p j) (q_pos p n)
  calc
    _ ≤ min (q p j) (q p n) * (2*(y j^2 + (x j-y j)^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x j-2*y j)]) ht.le
    _ = 2*(min (q p j) (q p n)*y j^2 + min (q p j) (q p n)*(x j-y j)^2) := by ring
    _ ≤ _ := by gcongr <;> simp

theorem evalPoly_fractional (hL : 0 < p.L) (h : ScalarBudget l b C F) (hl : 1 ≤ l)
    (hp : ValidPolys p S u v e b) (hs : s ∈ Ioc 0 1) (r : Finset ℕ) :
    ∑ j ∈ r, (q p j)^s * scalarMode p (evalPoly p S F e u v) j ^ 2 ≤
      (2*C^2) * (1 + sumEnergy p s S u v) := by
  apply power_comparison hL hs r S (fun j => scalarMode p (evalPoly p S F e u v) j ^ 2)
    (inputSq u v)
  intro n
  let T := S.filter (· ≤ n)
  have ht : T ⊆ S := Finset.filter_subset _ _
  have h₁ := evalPoly_order_one hL h hl (hp.restrict ht) r
  have h₂ := evalPoly_remainder hL h hl hp ht r
  apply (min_mode_comparison p r n _ (scalarMode p (evalPoly p T F e u v))).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ (q_pos p n).le)) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (min_energy_bound p S n u v)) (by positivity : 0 ≤ 2*C^2))
  exact le_of_eq (by dsimp only [T]; ring)


end FoldManifolds
