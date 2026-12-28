module
public import Solution.Composition.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-one chain rule and the order-zero remainder of a finite projection
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S T : Finset ℕ} {F : Scalar} {b C e : ℝ} {l : ℕ}
  {u v : ℕ → ℝ}

def inputSq (u v : ℕ → ℝ) (j : ℕ) := (u j)^2 + (v j)^2

theorem inputSq_nonneg (u v : ℕ → ℝ) (j : ℕ) : 0 ≤ inputSq u v j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pair_size_sq (x y : ℝ) : ‖(x,y,(0:ℝ))‖^2 ≤ x^2+y^2 := by
  simp only [Prod.norm_mk, Real.norm_eq_abs,abs_zero,max_eq_left (abs_nonneg y)]
  rcases max_choice |x| |y| with h|h <;> rw [h,sq_abs] <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem integralX_const (p : Data) (c : ℝ) : integralX p (fun _ => c) = c*p.L := by
  rw [integralX,intervalIntegral.integral_const,smul_eq_mul]; ring

variable (hL : 0 < p.L) (h : ScalarBudget l b C F) (hl : 1 ≤ l)
  (hp : ValidPolys p S u v e b)

include h hp in
theorem evalPoly_deriv {s : ℝ} (hs : s ∈ spatial p) :
    HasDerivAt (evalPoly p S F e u v) (evalPolyD p S F e u v s) s :=
  ((h.2 _ (hp.mem hs)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    (pairPoly_deriv p S u v e s)

include h hp in
theorem evalPoly_continuous : ContinuousOn (evalPoly p S F e u v) (spatial p) :=
  fun _ hs => (evalPoly_deriv h hp hs).continuousAt.continuousWithinAt

include h hp in
theorem evalPolyD_continuous : ContinuousOn (evalPolyD p S F e u v) (spatial p) := by
  have hd : Continuous (pairPolyD p S u v) :=
    (polyD_continuous p S u).prodMk ((polyD_continuous p S v).prodMk continuous_const)
  intro s hs
  have hc := (h.2 _ (hp.mem hs)).1.continuousAt_fderiv (by simp)
  exact ((hc.comp (f := pairPoly p S u v e) (pairPoly_continuous p S u v e).continuousAt).clm_apply
    hd.continuousAt).continuousWithinAt

include h hp hl in
theorem evalPolyD_point {s : ℝ} (hs : s ∈ spatial p) :
    (evalPolyD p S F e u v s)^2 ≤ C^2 * ((polyD p S u s)^2 + (polyD p S v s)^2) := by
  have hb := (fderiv ℝ F _).le_of_opNorm_le (h.derivative hl (hp.mem hs)) (pairPolyD p S u v s)
  rw [Real.norm_eq_abs] at hb
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left (pair_size_sq _ _) (sq_nonneg _))

include h hp hl hL in
theorem evalPolyD_energy :
    integralX p (fun s => evalPolyD p S F e u v s ^ 2) ≤
      (C^2 * ∑ j ∈ S, μ p j * inputSq u v j) * p.L := by
  have hu := (polyD_continuous p S u).continuousOn (s := spatial p) |>.fun_pow 2
  have hv := (polyD_continuous p S v).continuousOn (s := spatial p) |>.fun_pow 2
  have hi := integralX_mono hL ((evalPolyD_continuous h hp).fun_pow 2)
    ((hu.fun_add hv).const_mul (C^2)) (fun _ hs => evalPolyD_point h hl hp hs)
  rw [integralX_const_mul,integralX_add hL hu hv,polyD_energy hL S u,polyD_energy hL S v] at hi
  simp only [inputSq,mul_add,Finset.sum_add_distrib]
  exact hi.trans (le_of_eq (by ring))

include h hp hl hL in
theorem evalPoly_order_one (r : Finset ℕ) :
    ∑ j ∈ r, q p j * scalarMode p (evalPoly p S F e u v) j ^ 2 ≤
      C^2 * (1 + ∑ j ∈ S, μ p j * inputSq u v j) := by
  have hc := evalPoly_continuous h hp
  have hd := evalPolyD_continuous h hp
  have he := (derivative_bessel p hL hc hd (fun _ hs => evalPoly_deriv h hp hs) r).trans
    (evalPolyD_energy hL h hl hp)
  have h₀ := (scalar_bessel hL hc r).trans (integralX_mono hL (hc.fun_pow 2)
    (continuousOn_const (c := C^2)) (fun _ hs => by
      simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) (h.value (hp.mem hs)) 2))
  rw [integralX_const] at h₀
  simp only [q, add_mul, one_mul, Finset.sum_add_distrib, mul_add, mul_one]
  exact add_le_add ((mul_le_mul_iff_left₀ hL).mp h₀) ((mul_le_mul_iff_left₀ hL).mp he)

include h hp hl hL in
theorem evalPoly_remainder (ht : T ⊆ S) (r : Finset ℕ) :
    ∑ j ∈ r, (scalarMode p (evalPoly p S F e u v) j -
      scalarMode p (evalPoly p T F e u v) j)^2 ≤ C^2 * ∑ j ∈ S \ T, inputSq u v j := by
  have hc := evalPoly_continuous h hp
  have hc' := evalPoly_continuous h (hp.restrict ht)
  let V := S \ T
  have rows := cosine_rows hL V
  have hu : ContinuousOn (fun s => poly p V u s ^ 2) (spatial p) :=
    (rows.continuous u).continuousOn.fun_pow 2
  have hv : ContinuousOn (fun s => poly p V v s ^ 2) (spatial p) :=
    (rows.continuous v).continuousOn.fun_pow 2
  have hi := scalar_bessel hL (hc.sub hc') r
  simp_rw [scalarMode_sub p hL hc hc'] at hi
  apply (mul_le_mul_iff_left₀ hL).mp
  refine hi.trans ((integralX_mono hL ((hc.sub hc').fun_pow 2)
    ((hu.fun_add hv).const_mul (C^2)) ?_).trans ?_)
  · intro s hs
    have h₀ := h.lipschitz hl (hp.mem hs) ((hp.restrict ht).mem hs)
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
    rw [sq_abs,mul_pow] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    change ‖(poly p S u s - poly p T u s, poly p S v s - poly p T v s,e-e)‖^2 ≤ _
    rw [poly_sdiff ht,poly_sdiff ht,sub_self]
    exact pair_size_sq _ _
  · rw [integralX_const_mul,integralX_add hL hu hv]
    unfold poly
    rw [rows.parseval hL u,rows.parseval hL v]
    simp only [inputSq,Finset.sum_add_distrib,V]
    exact le_of_eq (by ring)


end FoldManifolds
