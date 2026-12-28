module
public import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fourier coordinates on the Neumann scale
-/

public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

/-- Component extensionality in the stored Hilbert coordinates. -/
theorem eq_of_coords {x y : X} (h : ∀ j, x j = y j) : x = y :=
  lp.ext (funext h)

theorem pack_apply {a : ℕ → ℝ} (ha : Memℓp a 2) (j : ℕ) : pack a j = a j := by
  rw [pack, dite_eq_left ha]

theorem mem_sq_iff {a : ℕ → ℝ} : Memℓp a 2 ↔ Summable fun j => (a j)^2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp [Real.norm_eq_abs, sq_abs]

theorem hasSum_sq (x : X) : HasSum (fun j => (x j)^2) (‖x‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (lp.hasSum_inner (𝕜 := ℝ) x x).congr_fun fun j => by rw [Real.inner_apply, sq]

theorem sum_sq_le (x : X) (s : Finset ℕ) : ∑ j ∈ s, (x j)^2 ≤ ‖x‖^2 := by
  rw [← (hasSum_sq x).tsum_eq]
  exact (hasSum_sq x).summable.sum_le_tsum s fun _ _ => sq_nonneg _

theorem norm_le_of_coords {x y : X} (h : ∀ j, |x j| ≤ |y j|) : ‖x‖ ≤ ‖y‖ :=
  lp.norm_mono (by norm_num) (fun j => by simpa only [Real.norm_eq_abs] using h j)

theorem coord_le (x : X) (j : ℕ) : |x j| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) x j

theorem pack_finite {a : ℕ → ℝ} {s : Finset ℕ} (ha : ∀ j ∉ s, a j = 0) :
    Memℓp a 2 :=
  mem_sq_iff.mpr (summable_of_ne_finset_zero (s := s) fun j hj => by simp [ha j hj])

@[simp] theorem axis_apply (i j : ℕ) : axis i j = if j = i then 1 else 0 := by
  apply pack_apply
  exact pack_finite (s := {i}) (fun j hj => ite_eq_right (by simpa using hj))

@[simp] theorem flat_apply (b : ℝ) (j : ℕ) : flat b j = if j = 0 then b else 0 := by
  apply pack_apply
  exact pack_finite (s := {0}) (fun j hj => ite_eq_right (by simpa using hj))

@[simp] theorem norm_axis (j : ℕ) : ‖axis j‖ = 1 := by
  have h : axis j = lp.single (E := fun _ : ℕ => ℝ) 2 j 1 := by
    apply eq_of_coords
    intro k
    simp [lp.single_apply, Pi.single_apply]
  rw [h, lp.norm_single (by norm_num), norm_one]

@[simp] theorem norm_flat (b : ℝ) : ‖flat b‖ = |b| := by
  have h : flat b = lp.single (E := fun _ : ℕ => ℝ) 2 0 b := by
    apply eq_of_coords
    intro k
    simp [lp.single_apply, Pi.single_apply]
  rw [h, lp.norm_single (by norm_num), Real.norm_eq_abs]

@[simp] theorem flat_zero : flat 0 = 0 := norm_eq_zero.mp (by simp)

theorem P_apply (n : ℕ) (x : X) (j : ℕ) :
    P n x j = if keeps n j then x j else 0 := by
  apply pack_apply
  apply (lp.memℓp x).mono'
  intro i
  by_cases h : keeps n i <;> simp [h]

@[simp] theorem P_pde (x : X) : P pde x = x :=
  eq_of_coords fun j => by simp [P_apply, keeps]

@[simp] theorem P_zero (n : ℕ) : P n 0 = 0 :=
  eq_of_coords fun j => by simp [P_apply]

@[simp] theorem P_idem (n : ℕ) (x : X) : P n (P n x) = P n x :=
  eq_of_coords fun j => by by_cases h : keeps n j <;> simp [P_apply, h]

@[simp] theorem P_flat (n : ℕ) (b : ℝ) : P n (flat b) = flat b := by
  apply eq_of_coords
  intro j
  rcases n with _|n <;> by_cases h : j = 0 <;> simp [P_apply, h, keeps, pde]

theorem P_one (x : X) : P 1 x = flat (x 0) := by
  apply eq_of_coords
  rintro (_ | j) <;> simp [P_apply, keeps, pde]

theorem norm_P_le (n : ℕ) (x : X) : ‖P n x‖ ≤ ‖x‖ := by
  refine norm_le_of_coords fun j => ?_
  by_cases h : keeps n j <;> simp [P_apply, h]

theorem coord_eq_zero_of_P {x : X} {n j : ℕ} (hn : 0 < n) (hx : P n x = x) (hj : n ≤ j) :
    x j = 0 := by
  simpa [P_apply, keeps, pde, hn.ne', not_lt.mpr hj] using
    congrArg (fun y : X => y j) hx.symm

theorem ext_apply (w : W) (j : ℕ) : ext w j = if j = 0 then 0 else w (j - 1) := by
  apply pack_apply
  rw [mem_sq_iff, ← summable_nat_add_iff 1]
  simpa using (hasSum_sq w).summable

@[simp] theorem ext_zero_apply (w : W) : ext w 0 = 0 := by simp [ext_apply]
@[simp] theorem ext_succ (w : W) (j : ℕ) : ext w (j+1) = w j := by simp [ext_apply]

@[simp] theorem tail_apply (x : X) (j : ℕ) : tail x j = x (j+1) :=
  pack_apply (mem_sq_iff.mpr ((summable_nat_add_iff 1).mpr (hasSum_sq x).summable)) j

@[simp] theorem tail_ext (w : W) : tail (ext w) = w :=
  eq_of_coords fun j => by simp

theorem ext_tail (x : X) : ext (tail x) = Q x := by
  apply eq_of_coords
  rintro (_ | j) <;> simp [Q, P_one]

@[simp] theorem ext_zero : ext 0 = 0 :=
  eq_of_coords fun j => by simp [ext_apply]

@[simp] theorem tail_zero : tail 0 = 0 :=
  eq_of_coords fun j => by simp

@[simp] theorem tail_flat (b : ℝ) : tail (flat b) = 0 :=
  eq_of_coords fun j => by simp

@[simp] theorem vOf_zero_apply (b : ℝ) (z : W) : vOf b z 0 = b := by
  simp [vOf]

@[simp] theorem tail_vOf (b : ℝ) (z : W) : tail (vOf b z) = z :=
  eq_of_coords fun j => by simp [vOf]

theorem vOf_decompose (x : X) : vOf (x 0) (tail x) = x := by
  rw [vOf, ext_tail, Q, P_one, add_sub_cancel]

theorem norm_tail_sq (x : X) : ‖tail x‖ ^ 2 = ‖x‖ ^ 2 - (x 0)^2 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_sq x)
  exact (hasSum_sq (tail x)).unique (by simpa using h)

@[simp] theorem norm_ext (w : W) : ‖ext w‖ = ‖w‖ := by
  have h := norm_tail_sq (ext w)
  simp only [tail_ext, ext_zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)

theorem norm_tail_le (x : X) : ‖tail x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_tail_sq]
  exact sub_le_self _ (sq_nonneg _)

theorem norm_Q_le (x : X) : ‖Q x‖ ≤ ‖x‖ := by
  rw [← ext_tail, norm_ext]
  exact norm_tail_le x

theorem norm_vOf_sq (b : ℝ) (w : W) : ‖vOf b w‖ ^ 2 = b^2 + ‖w‖^2 := by
  have h := norm_tail_sq (vOf b w)
  rw [tail_vOf, vOf_zero_apply] at h
  linarith

theorem clip_apply (n : ℕ) (w : W) (j : ℕ) :
    clip n w j = if keeps n (j+1) then w j else 0 := by
  simp [clip, P_apply]

@[simp] theorem clip_pde (w : W) : clip pde w = w := by simp [clip]
@[simp] theorem clip_zero (n : ℕ) : clip n 0 = 0 := by simp [clip]
@[simp] theorem clip_one (w : W) : clip 1 w = 0 := by simp [clip, P_one]
@[simp] theorem clip_idem (n : ℕ) (w : W) : clip n (clip n w) = clip n w :=
  eq_of_coords fun j => by by_cases h : keeps n (j+1) <;> simp [clip_apply, h]

theorem norm_clip_le (n : ℕ) (w : W) : ‖clip n w‖ ≤ ‖w‖ := by
  refine (norm_tail_le _).trans ((norm_P_le _ _).trans ?_)
  exact (norm_ext _).le

theorem clip_mem_ballN (n : ℕ) {r : ℝ} {w : W} (hw : ‖w‖ < r) : clip n w ∈ ballN n r :=
  ⟨clip_idem n w, (norm_clip_le _ _).trans_lt hw⟩

theorem zero_mem_ballN (n : ℕ) {r : ℝ} (hr : 0 < r) : (0 : W) ∈ ballN n r :=
  ⟨clip_zero n, by simpa using hr⟩

theorem coord_inner (x y : X) : HasSum (fun j => x j * y j) (inner ℝ x y) := by
  simpa only [Real.inner_apply] using (lp.hasSum_inner (𝕜 := ℝ) x y)

theorem P_tendsto (x : X) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
  apply (lp.hasSum_single (by norm_num) x).tendsto_sum_nat.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply eq_of_coords
  intro j
  rw [lp.coeFn_sum]
  rw [Finset.sum_apply]
  simp [lp.single_apply, Pi.single_apply, P_apply, keeps, pde, hn.ne']


end FoldManifolds
