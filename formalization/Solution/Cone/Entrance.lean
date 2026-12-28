module
public import Solution.Cone.Relax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearization of the velocity around the fixed entry root
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

theorem MovingFields.kept_speed (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (ht : t ∈ Icc (2*a/e) u) :
    P n (fastVelocity p n e Y t) = fastVelocity p n e Y t := by
  apply lp.ext
  funext j
  rw [P_apply]
  split
  · rfl
  next hj =>
    have hk := congrArg (fun x : X => x j) (m.physical.retained (m.inclusion ht)).1
    simp only [P_apply,ite_eq_right hj] at hk
    rw [fastVelocity,Diffusion.diff_apply ht (fun _ ht => m.fast_rows h ht)]
    simp only [fastPath,← hk,mul_zero,Function.comp_apply,fastInput,P_apply,ite_eq_right hj,add_zero]

theorem Sections.entry_derivatives (q : Sections p) :
    fu p.R (ub p,p.b,0) = pb p ∧ fv p.R (ub p,p.b,0) = qb p := by
  obtain ⟨A,V,B,h⟩ := q.scalar
  have hx := abs_le.mp ((le_max_left _ _).trans h.upper.le)
  have hv := abs_le.mp ((abs_of_pos q.1).trans_le h.vertical.le)
  have hf := ((h.graph _ hx).2.2.2 _ hv).1
  exact ⟨(hasDerivAt_fast_u hf).deriv.symm,(hasDerivAt_fast_v hf).deriv.symm⟩

theorem Sections.entry_balance (q : Sections p) (hx : P n x = x) :
    P n (fu p.R (ub p,p.b,0) • x + fv p.R (ub p,p.b,0) • flat (-e)) =
      pb p • (x - flat (e*baseSlope p)) := by
  rw [q.entry_derivatives.1,q.entry_derivatives.2,P_add,P_smul,P_smul,P_flat,hx,smul_sub,
    sub_eq_add_neg]
  congr 1
  apply lp.ext
  funext j
  simp only [lp.coeFn_smul,lp.coeFn_neg,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,flat_apply]
  split
  · have hi : pb p * baseSlope p = qb p := mul_div_cancel₀ _ q.2.2.2.2.1.ne
    rw [← mul_assoc,mul_right_comm (pb p),hi,mul_neg]
  · simp

def startError (p : Data) (l : ℕ) (b C a D₀ r : ℝ) :=
  slopeCost p l b C*D₀ + compositionLip p b C l*speedBound p l b C a r

def startVel (p : Data) (n : ℕ) (e : ℝ) (Y : Path) (t : ℝ) :=
  fastVelocity p n e Y t - flat (e*baseSlope p)

theorem MovingFields.start_load (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (q : Sections p) (he : e ≤ p.b) (he' : e ≤ D₀)
    (ht : t ∈ Icc (2*a/e) u) (hr : ‖Y t-flatPair (ub p) p.b‖ ≤ D₀) :
    ‖speedLoad h n e Y (fullSpeed p n e Y) t + (-pb p) • startVel p n e Y t‖ ≤
      startError p l b C a D₀ r*(‖startVel p n e Y t‖+(baseSlope p+1)*e) := by
  have hi := h.speed_error_two (v₀ := fullSpeed p n e Y t) (n := n) (m.region _ (m.inclusion ht))
    ⟨m.rate,he⟩ ((le_max_left _ _).trans q.2.2.1.le)
    ((abs_of_pos q.1).trans_le (by linarith [q.1])) he' hr (m.speed_closed h ht)
  simp only [fullSpeed,pt_fst] at hi
  rw [q.entry_balance (m.kept_speed h ht)] at hi
  rw [neg_smul,← sub_eq_add_neg]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (add_nonneg (mul_nonneg h.linear_pos.le
    (m.rate.le.trans he')) (mul_nonneg (compositionLip_nonneg p b C l) (show 0 ≤ speedBound p l b C a r from norm_nonneg _))))
  have hu := norm_le_norm_sub_add (fastVelocity p n e Y t) (flat (e*baseSlope p))
  rw [norm_flat,abs_of_pos (mul_pos m.rate q.slope)] at hu
  unfold startVel
  linarith only [hu]

end FoldManifolds
