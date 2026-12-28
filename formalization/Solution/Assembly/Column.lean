module
public import Solution.Variation.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A response column with independent uniform and exponential coefficients
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B N M U P a b d x : ℝ} {j k n m : ℕ} {y : E}
  {F X₀ : Path}

structure ResponseColumn (p : Data) (e : ℝ) (j : ℕ) (D U P a d b : ℝ) (y : E) : Prop where
  off : OffRows p e j (D*P) (D*b) y
  principal : |y.snd j| ≤ U*(a+d*P)+(D*P*rowDecay p j+D*b)

theorem ResponseColumn.scale {c : ℝ} (h : ResponseColumn p e j D U P a d b y)
    (he : 0 ≤ e) (hd : 0 ≤ D) (hp : 0 ≤ P) (hb : 0 ≤ b) (hc : |c| ≤ 1) :
    ResponseColumn p e j D U P a d b (c • y) := by
  refine ⟨h.off.scale he (mul_le_of_le_one_left (by positivity) hc)
    (mul_le_of_le_one_left (by positivity) hc),?_⟩
  rw [WithLp.smul_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h.principal

theorem ResponseColumn.zero (he : 0 ≤ e) (hd : 0 ≤ D) (hu : 0 ≤ U) (hp : 0 ≤ P)
    (ha : 0 ≤ a) (hd' : 0 ≤ d) (hb : 0 ≤ b) :
    ResponseColumn p e j D U P a d b 0 := by
  refine ⟨.zero he (by positivity) (by positivity),?_⟩
  simp only [WithLp.zero_snd,lp.coeFn_zero,Pi.zero_apply,abs_zero]
  unfold rowDecay; positivity

theorem Drive.column {af as₀ : ℝ → ℝ} (h : Drive p e j L R D τ x P (N*d*P) b F X₀ af as₀)
    (g : ResponseGate p e j L R H D) (ha : |x| ≤ a) (hd : 0 ≤ d) (hn : 0 ≤ N)
    (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (D^32) (2*H*(1+N)) P a d b (X₀ t) := by
  have hh := zero_le_one.trans g.H_one
  have hp := h.nonneg
  have ha' := (abs_nonneg x).trans ha
  refine ⟨h.offRows g ht,(h.principal g ht).trans (add_le_add ?_ le_rfl)⟩
  rw [mul_assoc (2*H)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [ha,mul_nonneg hn ha',mul_nonneg hd hp]

/-- A squared-sum bound together with nonnegativity at every active index. -/
structure SquareBound (m n : ℕ) (A : ℝ) (f : ℕ → ℝ) : Prop where
  nn : 0 ≤ A
  pos : ∀ j ∈ Ico m n, 0 ≤ f j
  sum : ∑ j ∈ Finset.Ico m n, f j ^ 2 ≤ A^2

namespace SquareBound
variable {f g : ℕ → ℝ} (h : SquareBound m n A f)
include h

theorem scale (hc : 0 ≤ D) : SquareBound m n (D*A) (fun j => D*f j) := by
  refine ⟨mul_nonneg hc h.nn,fun _ hj => mul_nonneg hc (h.pos _ hj),?_⟩
  simp only [mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.sum (sq_nonneg _)

theorem split (h' : SquareBound m n B g) :
    SquareBound m n (2*A+2*B) (fun j => f j + g j) := by
  have := h.nn
  have := h'.nn
  exact ⟨by positivity,fun _ hj => add_nonneg (h.pos _ hj) (h'.pos _ hj),
    sum_square_split _ _ _ h.sum h'.sum h.nn h'.nn⟩

theorem mono (hc : A ≤ B) (hg : ∀ j ∈ Ico m n, g j ∈ Icc 0 (f j)) : SquareBound m n B g :=
  ⟨h.nn.trans hc,fun _ hj => (hg _ hj).1,(Finset.sum_le_sum fun j hj =>
    pow_le_pow_left₀ (hg j (Finset.mem_Ico.mp hj)).1 (hg j (Finset.mem_Ico.mp hj)).2 2).trans
    (h.sum.trans (pow_le_pow_left₀ h.nn hc _))⟩

theorem restrict (hl : m ≤ j) (hr : k ≤ n) : SquareBound j k A f := by
  have hs : Ico j k ⊆ Ico m n := Ico_subset_Ico hl hr
  exact ⟨h.nn,fun _ hi => h.pos _ (hs hi),(Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico hl hr) (fun _ _ _ => sq_nonneg _)).trans h.sum⟩

theorem le (hj : j ∈ Ico m n) : f j ≤ A :=
  le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => f i^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_Ico.mpr hj)).trans h.sum) h.nn

omit h in
theorem vector (v : X) (m n : ℕ) : SquareBound m n ‖v‖ (fun j => |v j|) :=
  ⟨norm_nonneg _,fun _ _ => abs_nonneg _,by simpa only [sq_abs] using sum_sq_le v (Finset.Ico m n)⟩

omit h in
theorem decay (hh : 1/2 < p.h) (hm : 0 < m) (n : ℕ) :
    SquareBound m n (seriesConstant p*(m:ℝ)^(-deltaH p)) (rowDecay p) :=
  ⟨by unfold seriesConstant; positivity,fun j hj => (rowDecay_pos _ (hm.trans_le hj.1)).le,
    rowSeries_interval hh hm n⟩

end SquareBound

end FoldManifolds
