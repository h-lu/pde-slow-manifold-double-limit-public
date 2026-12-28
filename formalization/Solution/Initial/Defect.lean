module
public import Solution.Curvature.Detector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak fast residual and its propagation on the unit time interval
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

theorem resolventBound (p : Data) (j) : |(FoldManifolds.q p j)⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (q_pos p j))]
  exact inv_le_one_of_one_le₀ (one_le_q _ _)

def resolvent (p : Data) : X →L[ℝ] X := diagonalCL (resolventBound p)

theorem resolvent_row (p : Data) (x : X) (j) :
    resolvent p x j = (FoldManifolds.q p j)⁻¹*x j :=
  diagonal_apply (resolventBound p) _ _

theorem resolvent_norm (p : Data) (x : X) : ‖resolvent p x‖ ≤ ‖x‖ :=
  (diagonal_norm_le (resolventBound p) _).trans_eq (one_mul _)

def defect (p : Data) (x y : X) := resolvent p (x+y)-x

theorem defect_row (p : Data) (x y : X) (j) :
    defect p x y j = (FoldManifolds.q p j)⁻¹*(-μ p j*x j+y j) := by
  rw [defect,lp.coeFn_sub,Pi.sub_apply,resolvent_row,lp.coeFn_add,Pi.add_apply]
  apply mul_left_cancel₀ (q_pos p j).ne'
  rw [mul_sub,mul_inv_cancel_left₀ (q_pos p j).ne',mul_inv_cancel_left₀ (q_pos p j).ne',
    FoldManifolds.q]
  ring

theorem defect_sub (p : Data) (x y x' y' : X) :
    defect p x y-defect p x' y' = defect p (x-x') (y-y') := by
  simp only [defect,map_add,map_sub]
  abel

theorem defect_bound (p : Data) (x y : X) : ‖defect p x y‖ ≤ 2*‖x‖+‖y‖ := by
  refine (norm_sub_le _ _).trans ?_
  linarith only [resolvent_norm p (x+y),norm_add_le x y]

theorem Elliptic.defect_zero (h : Elliptic p pde w.fst w.snd) (hs : s ≤ p.h) :
    defect p (lower p s w.fst) (lower p s (composeX p p.R.f 0 w)) = 0 := by
  refine eq_of_coords fun j => ?_
  have hi := h.coeff j
  rw [P_pde] at hi
  change μ p j*w.fst j = composeX p p.R.f 0 w j at hi
  rw [defect_row,lower_coord p hs,lower_coord p hs,← hi,lp.coeFn_zero,Pi.zero_apply]
  ring

theorem Diffusion.resolvent_move {f g : ℝ → X}
    (h : Diffusion (μ p) 0 1 f g) (hs : s ≤ p.h) (ht : t ∈ Icc 0 1)
    (hb : ∀ r ∈ Icc 0 1, ‖defect p (lower p s (f r)) (lower p s (g r))‖ ≤ C) :
    ‖resolvent p (lower p s (f t-f 0))‖ ≤ C := by
  let v := fun r => lower p s (f r)
  let z := fun r => lower p s (g r)
  have hv : ContinuousOn v (Icc 0 1) := (lowerCL hs).continuous.comp_continuousOn h.cont
  have hz : ContinuousOn z (Icc 0 1) := (lowerCL hs).continuous.comp_continuousOn h.load
  have hd : Diffusion (fun _ => 0) 0 1 (fun r => resolvent p (v r))
      (fun r => defect p (v r) (z r)) := by
    refine ⟨zero_le_one,(resolvent p).continuous.comp_continuousOn hv,
      ((resolvent p).continuous.comp_continuousOn (hv.add hz)).sub hv,fun r hr j => ?_⟩
    simp only [v,z,neg_zero,zero_mul,zero_add,resolvent_row,defect_row,lower_coord p hs]
    rw [show ∀ A B c : ℝ, -μ p j*(c*A)+c*B = c*(-μ p j*A+B) by intros; ring]
    exact ((h.ode r hr j).const_mul _).const_mul _
  have he (t : ℝ) (x : X) (ht : 0 ≤ t) : fieldHeat (fun _ => 0) t x = x :=
    eq_of_coords fun j => by rw [fieldHeat_apply (fun _ => le_rfl) ht]; simp
  have hi := hd.integral (fun _ => le_rfl) ht
  rw [he _ _ (sub_nonneg.mpr ht.1)] at hi
  rw [lower_sub p hs,map_sub]
  change ‖resolvent p (v t)-resolvent p (v 0)‖ ≤ C
  rw [hi,add_sub_cancel_left]
  refine le_trans (b := C*|t-0|) (intervalIntegral.norm_integral_le_of_norm_le_const ?_) ?_
  · rw [uIoc_of_le ht.1]
    intro r hr
    rw [he _ _ (sub_nonneg.mpr hr.2)]
    exact hb r ⟨hr.1.le,hr.2.trans ht.2⟩
  rw [sub_zero,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (hb t ht)) ht.2

end FoldManifolds

