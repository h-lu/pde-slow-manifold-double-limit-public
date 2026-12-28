module
public import Solution.Spectral.Interactions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products in the whole range of observation orders
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- Finite tests suffice for membership and a norm estimate. -/
theorem pack_of_dual_bound {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (r : Finset ℕ) (z : X), (∑ l ∈ r, f l * z l) ≤ B * ‖z‖) :
    Memℓp f 2 ∧ ‖pack f‖ ≤ B := by
  have hf : ∀ r : Finset ℕ, ∑ l ∈ r, (f l)^2 ≤ B^2 := by
    intro r
    let z := pack fun l => if l ∈ r then f l else 0
    have hz : ∀ l, z l = if l ∈ r then f l else 0 :=
      pack_apply (pack_finite (s := r) (by intro j hj; simp [hj]))
    have he : ‖z‖^2 = ∑ l ∈ r, (f l)^2 := by
      refine ((hasSum_sq z).unique (hasSum_sum_of_ne_finset_zero
        (s := r) (by intro j hj; simp [hz, hj]))).trans ?_
      exact Finset.sum_congr rfl fun j hj => by rw [hz, ite_eq_left hj]
    have hi : ‖z‖^2 ≤ B * ‖z‖ := by
      rw [he]
      refine le_trans (le_of_eq ?_) (h r z)
      exact Finset.sum_congr rfl fun j hj => by rw [hz, ite_eq_left hj, sq]
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [norm_nonneg z] : ‖z‖ ≤ B) _
  have hmem := mem_sq_iff.mpr (summable_of_sum_le (fun l => sq_nonneg _) hf)
  refine ⟨hmem, le_of_sq_le_sq (le_of_tendsto (hasSum_sq (pack f)) ?_) hB⟩
  exact Eventually.of_forall fun r => by simpa only [pack_apply hmem] using hf r

theorem triSum_all (s t r : Finset ℕ) (w x y z : X) :
    (∑ j ∈ s, ∑ k ∈ t, ∑ l ∈ r, if Resonant j k l then
      (|w j| + |w k| + |w l|) * |x j| * |y k| * |z l| else 0) ≤
        6 * ‖w‖ * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h₂ := triSum_le t s r w y x z
  rw [triSum_swap] at h₂
  have h₃ := triSum_le r s t w z x y
  rw [triSum_swap, triSum_flip] at h₃
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add (triSum_le s t r w x y z)
    h₂) h₃).trans (le_of_eq (by ring)))
  simp only [triSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  by_cases h : Resonant j k l <;> simp [h]
  ring

variable (p : Data)

def triple (j k l : ℕ) :=
  (∫ s in (-p.L/2)..(p.L/2), basis p j s * basis p k s * basis p l s) / p.L

def productCoeff (u v : X) (l : ℕ) :=
  (∫ s in (-p.L/2)..(p.L/2), field p u s * field p v s * basis p l s) / p.L

def productScale := 48 * (4:ℝ)^(p.h/2) * ‖weights p‖

theorem productScale_nonneg : 0 ≤ productScale p := by unfold productScale; positivity

theorem triple_le (hL : 0 < p.L) (j k l : ℕ) : |triple p j k l| ≤ 8 := by
  rw [triple, abs_div, abs_of_pos hL, div_le_iff₀ hL, ← Real.norm_eq_abs]
  have he : |p.L/2 - -p.L/2| = p.L := by rw [show p.L/2 - -p.L/2 = p.L by ring, abs_of_pos hL]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8) ?_).trans (by rw [he])
  intro s _
  simp only [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ 2 * 2 * (2:ℝ) := by
      gcongr <;> exact abs_basis_le p _ _
    _ = _ := by norm_num

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem product_term_le {i : ℝ} (hi : i ∈ Icc (-p.h) p.h) (u v z : X) (j k l : ℕ) :
    (q p l)^(i/2) * (coeff p u j * (coeff p v k * triple p j k l)) * z l ≤
      (8 * (4:ℝ)^(p.h/2)) * (if Resonant j k l then
      (|weights p j| + |weights p k| + |weights p l|) * |u j| * |lower p i v k| * |z l| else 0) := by
  by_cases h : Resonant j k l
  · rw [ite_eq_left h]
    have hk := Real.rpow_pos_of_pos (q_pos p k) (i/2)
    have hj := Real.rpow_pos_of_pos (q_pos p j) (-p.h/2)
    have hl := Real.rpow_pos_of_pos (q_pos p l) (i/2)
    refine (le_abs_self _).trans ?_
    rw [lower_apply p hi.2, show coeff p u j = (q p j)^(-p.h/2) * u j from rfl]
    simp only [abs_mul, abs_of_pos hk, abs_of_pos hj, abs_of_pos hl]
    calc
      _ = ((q p j)^(-p.h/2) * ((q p l)^(i/2) / (q p k)^(i/2))) * |triple p j k l| *
          (|u j| * ((q p k)^(i/2) * |coeff p v k|) * |z l|) := by field_simp
      _ ≤ ((4:ℝ)^(p.h/2) * (|weights p j| + |weights p k| + |weights p l|)) * 8 *
          (|u j| * ((q p k)^(i/2) * |coeff p v k|) * |z l|) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (tri_weight_le p hh hL hi h)
          (triple_le p hL _ _ _) (abs_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  · have he := not_or.mp (mt (resonant_iff j k l).mpr h)
    simp [h, triple, integral_triple_zero p hL he.1 he.2]

theorem product_sum_le {i : ℝ} (hi : i ∈ Icc (-p.h) p.h) (u v z : X)
    (s t r : Finset ℕ) :
    (∑ l ∈ r, (q p l)^(i/2) * (∑ j ∈ s, coeff p u j *
      ∑ k ∈ t, coeff p v k * triple p j k l) * z l) ≤
      productScale p * ‖u‖ * ‖lower p i v‖ * ‖z‖ := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (triSum_all s t r (weights p) u
    (lower p i v) z) (by positivity : 0 ≤ 8 * (4:ℝ)^(p.h/2))).trans (le_of_eq ?_))
  · simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      product_term_le p hh hL hi u v z j k l
  · unfold productScale
    ring

theorem hasSum_product_inner (v : X) (j l : ℕ) :
    HasSum (fun k => coeff p v k * triple p j k l)
      ((∫ s in (-p.L/2)..(p.L/2), basis p j s * field p v s * basis p l s) / p.L) := by
  have h := hasSum_field_integral p hh hL v (g := fun s => basis p j s * basis p l s)
    (by fun_prop) (C := 2*2) (fun s => by
      rw [abs_mul]; gcongr <;> exact abs_basis_le p _ s)
  have e : ∀ s, basis p j s * field p v s * basis p l s =
      field p v s * (basis p j s * basis p l s) := by intro; ring
  simp_rw [e]
  refine (h.div_const _).congr_fun fun k => ?_
  simp only [triple, mul_div_assoc, mul_assoc, mul_left_comm (basis p j _) (basis p k _)]

theorem hasSum_product_outer (u v : X) (l : ℕ) :
    HasSum (fun j => coeff p u j *
      ((∫ s in (-p.L/2)..(p.L/2), basis p j s * field p v s * basis p l s) / p.L))
      (productCoeff p u v l) := by
  have h := hasSum_field_integral p hh hL u (g := fun s => field p v s * basis p l s)
    ((continuous_field p hh hL _).mul (continuous_basis p _))
    (C := 2 * ‖weights p‖ * ‖v‖ * 2) (fun s => by
      rw [abs_mul]
      exact mul_le_mul (abs_field_le p hh hL v s) (abs_basis_le _ _ _) (abs_nonneg _) (by positivity))
  simp only [productCoeff, mul_assoc]
  refine (h.div_const _).congr_fun fun j => ?_
  rw [mul_div_assoc]

/-- The multiplier bound holds for every second input. The passage to the
two infinite series uses successive scalar limits against finite tests. -/
theorem product_norm {i : ℝ} (hi : i ∈ Icc (-p.h) p.h) (u v : X) :
    let f := fun l => (q p l)^(i/2) * productCoeff p u v l
    Memℓp f 2 ∧ ‖pack f‖ ≤ productScale p * ‖u‖ * ‖lower p i v‖ := by
  have hS := productScale_nonneg p
  apply pack_of_dual_bound (by positivity)
  intro r z
  refine le_of_tendsto (tendsto_finsetSum r (fun l _ =>
    (((hasSum_product_outer p hh hL u v l).tendsto_sum_nat.const_mul
      ((q p l)^(i/2))).mul_const (z l)))) (Eventually.of_forall fun n => ?_)
  refine le_of_tendsto (tendsto_finsetSum r (fun l _ =>
    (((tendsto_finsetSum (Finset.range n) (fun j _ =>
      ((hasSum_product_inner p hh hL v j l).tendsto_sum_nat.const_mul
        (coeff p u j)))).const_mul ((q p l)^(i/2))).mul_const (z l))))
    (Eventually.of_forall fun m => ?_)
  exact product_sum_le p hh hL hi u v z (Finset.range n) (Finset.range m) r

theorem mode_product_bound {i : ℝ} (hi : i ∈ Icc (-p.h) p.h) (u v : X) :
    let a := mode p (fun x => x.1*x.2.1) 0 (pt u v)
    Memℓp a 2 ∧ ‖lower p i (pack a)‖ ≤ productScale p * ‖u‖ * ‖lower p i v‖ := by
  let a := fun l => (q p l)^(p.h/2) * productCoeff p u v l
  have hmem : Memℓp a 2 := (product_norm p hh hL (i := p.h) ⟨by linarith, le_rfl⟩ u v).1
  refine ⟨hmem, ?_⟩
  obtain ⟨hi', hb⟩ := product_norm p hh hL hi u v
  refine le_trans (le_of_eq (congrArg norm (eq_of_coords ?_))) hb
  intro j
  change lower p i (pack a) j = _
  rw [lower_coord p hi.2, pack_apply hmem, pack_apply hi']
  dsimp [a]
  rw [← mul_assoc, ← Real.rpow_add (q_pos _ _), show (i-p.h)/2 + p.h/2 = i/2 by ring]

def algebraConstant := max 1 (max (2 * ‖weights p‖) (productScale p))

theorem algebraBound : AlgebraBound p (algebraConstant p) := by
  refine ⟨le_max_left _ _, fun u s => (abs_field_le p hh hL u s).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
    fun i hi u v _ => ?_⟩
  obtain ⟨hm, hb⟩ := mode_product_bound p hh hL hi u v
  refine ⟨hm, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)) (norm_nonneg _)

omit hh hL in
/-- The first assertion of Theorem 10.6. Only the order enters the choice. -/
theorem exists_algebraBound (h : ℝ) (h₀ : 1/2 < h) :
    ∃ C ≥ 1, ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a C := by
  let d : Data := ⟨h,Real.pi,quadratic 0,fun _ => 0,0,0,0,0,0⟩
  refine ⟨algebraConstant d, le_max_left _ _, ?_⟩
  rintro ⟨h',L,R,χ,d',b,ρ,B,r⟩ (rfl : h' = h) (rfl : L = Real.pi)
  exact algebraBound _ h₀ Real.pi_pos

end FoldManifolds

