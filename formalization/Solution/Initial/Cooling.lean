module
public import Solution.Initial.Frequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow heat damping of a single wave above a finite background
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem low_heat_change (hn : 0 < n) (hy : P n y = y) (he : 0 ≤ e) (ht : t ∈ Icc 0 1) (p : Data) :
    ‖fieldHeat (fun i => e*μ p i) t y-y‖ ≤ e*μ p n*‖y‖ := by
  refine norm_le_of_coords_mul (mul_nonneg he (μ_nonneg _ _)) fun i => ?_
  rw [lp.coeFn_sub,Pi.sub_apply,fieldHeat_apply (fun i => mul_nonneg he (μ_nonneg p i)) ht.1,
    ← sub_one_mul,abs_mul]
  by_cases hi : i ≤ n
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h := exp_gap (mul_nonneg (mul_nonneg he (μ_nonneg p i)) ht.1)
      (show (1:ℝ) ∈ Ioc 0 1 from ⟨one_pos,le_rfl⟩)
    rw [Real.rpow_one] at h
    rw [neg_mul]
    exact h.trans ((mul_le_of_le_one_right (mul_nonneg he (μ_nonneg p i)) ht.2).trans
      (mul_le_mul_of_nonneg_left (μ_mono p hi) he))
  have hh := P_eq_iff.mp hy i (show ¬keeps n i by unfold keeps pde; omega)
  simp [hh]

theorem high_heat_change (he : 0 ≤ e) (ht : t ∈ Icc 0 1)
    (hσ : Real.exp (-(e*μ p j)*t) = σ) (d : ℝ) (y : X) :
    fieldHeat (fun i => e*μ p i) t (y+d • axis j) =
      fieldHeat (fun i => e*μ p i) t y+(σ*d) • axis j := by
  apply eq_of_coords
  intro i
  simp only [fieldHeat_apply (fun i => mul_nonneg he (μ_nonneg p i)) ht.1,
    lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis_apply]
  by_cases hi : i = j
  · subst i
    rw [hσ]
    ring
  simp [hi]

def coolingPrice (p : Data) (l : ℕ) (b C : ℝ) (y : X) :=
  μ p 3*‖y‖+(1+compositionBound p b C l)

theorem coolingPrice_nn (p : Data) (l : ℕ) (b C : ℝ) (y : X) :
    0 ≤ coolingPrice p l b C y :=
  add_nonneg (mul_nonneg (μ_nonneg _ _) (norm_nonneg _))
    (add_nonneg zero_le_one (Real.sqrt_nonneg _))

theorem MovingFields.cooling (h : MovingFields p pde l K b C e u r a Y)
    (m : ForceJets p l K b C M) (hu : 1 ≤ u)
    (hy : P 3 y = y) (hi : (Y 0).snd = y+d • axis j)
    (ht : t ∈ Icc 0 1) (hσ : Real.exp (-(e*μ p j)*t) = σ) :
    ‖(Y t).snd-(y+(σ*d) • axis j)‖ ≤ coolingPrice p l b C y * e := by
  let ν := fun i => e*μ p i
  have he := h.rate.le
  have hn (i) : 0 ≤ ν i := mul_nonneg he (μ_nonneg _ _)
  have hv := h.physical.slow_input.integral hn (Icc_subset_Icc_right hu ht)
  let B := 1+compositionBound p b C l
  have hB : 0 ≤ B := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hj : ‖∫ v in (0:ℝ)..t, fieldHeat ν (t-v) (e • slowInput p pde e (Y v))‖ ≤ e*B := by
    refine le_trans (b := e*B*|t-0|) (intervalIntegral.norm_integral_le_of_norm_le_const ?_) ?_
    · rw [uIoc_of_le ht.1]
      intro v hv
      have hi := fieldHeat_decay le_rfl hn (sub_nonneg.mpr hv.2) (e • slowInput p pde e (Y v))
      rw [neg_zero,zero_mul,Real.exp_zero,one_mul,norm_smul,Real.norm_of_nonneg he] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left
        (m.slow_input (h.region _ ⟨hv.1.le,hv.2.trans (ht.2.trans hu)⟩) _) he)
    rw [sub_zero,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (mul_nonneg he hB) ht.2
  change ‖slowPath Y t-_‖ ≤ _
  rw [hv,sub_zero,show slowPath Y 0 = _ from hi,high_heat_change he ht hσ,add_sub_right_comm,
    add_sub_add_right_eq_sub]
  refine (norm_add_le _ _).trans ((add_le_add (low_heat_change (by decide) hy he ht p) hj).trans_eq ?_)
  unfold B coolingPrice
  ring

theorem slow_sample_distance (hh : 1/2 < p.h) (hd : 0 < d) (hσ : σ ∈ Icc (1/2) 1)
    (hx : ‖x-(y+(σ*d) • axis j)‖ ≤ crest p j d^2) :
    ‖lower p (-p.h) (x-(y+d • axis j))‖ ≤ (1+1/d)*crest p j d^2 := by
  have hs : -p.h ≤ p.h := by linarith
  have he : lower p (-p.h) (axis j) = (waveWeight p j^2) • axis j := by
    apply eq_of_coords
    intro i
    rw [lower_coord p hs,weight_sq,lp.coeFn_smul,Pi.smul_apply,axis_apply,smul_eq_mul]
    by_cases hi : i = j
    · subst i; rw [show (-p.h-p.h)/2 = -p.h by ring]
    simp [hi]
  rw [show x-(y+d • axis j) =
    (x-(y+(σ*d) • axis j))+(σ*d-d) • axis j by rw [sub_smul]; abel,
    lower_add p hs,lower_smul hs,he,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_lower_le _ hs _).trans hx) ?_)
  rw [norm_smul,norm_smul,norm_axis,mul_one,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),
    crest,mul_pow,← mul_assoc,one_div,pow_two d,inv_mul_cancel_left₀ hd.ne']
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith [hσ.1],by nlinarith [hσ.2]⟩) (sq_nonneg _)

end FoldManifolds

