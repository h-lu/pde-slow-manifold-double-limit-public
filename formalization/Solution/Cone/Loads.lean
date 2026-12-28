module
public import Solution.Cone.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean and transverse components of the time differentiated forcing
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
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

def speedError (p : Data) (l : ℕ) (b C a r : ℝ) :=
  slopeCost p l b C*r + compositionLip p b C l*speedBound p l b C a r

theorem Q_add (x y : X) : Q (x+y) = Q x + Q y := removeCL.map_add _ _
theorem Q_smul (a : ℝ) (x : X) : Q (a • x) = a • Q x := removeCL.map_smul _ _
@[simp] theorem Q_flat (v : ℝ) : Q (flat v) = 0 := by simp [Q]
theorem Q_retained (n : ℕ) (x : X) : Q (P n x) = P n (Q x) := by
  rw [Q,Q,P_one,P_one,P_sub,P_flat,P_apply,ite_eq_left
    (show keeps n 0 from by unfold keeps pde; omega)]

theorem split_velocity {X Y : FoldManifolds.X}
    (h : ‖Y-P n (a • X + v • flat (-e))‖ ≤ R) :
    a*X 0+(-v)*e-R ≤ Y 0 ∧ ‖Q Y‖ ≤ |a| * ‖Q X‖ + R := by
  have h₁ := (abs_le.mp ((coord_le _ 0).trans h)).1
  simp only [lp.coeFn_sub,Pi.sub_apply,P_apply,ite_eq_left
    (show keeps n 0 from by unfold keeps pde; omega),lp.coeFn_add,Pi.add_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,flat_apply,ite_true] at h₁
  have hh := (norm_Q_le _).trans h
  rw [Q_sub,Q_retained,Q_add,Q_smul,Q_smul,Q_flat,smul_zero,add_zero] at hh
  refine ⟨by linarith,?_⟩
  have hm := norm_P_le n (a • Q X)
  rw [norm_smul,Real.norm_eq_abs] at hm
  linarith [norm_le_norm_sub_add (Q Y) (P n (a • Q X))]

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem speed_error_limit (ha : 0 < a) :
    Tendsto (speedError p l b C a) (𝓝 0) (𝓝 0) := by
  simpa using! ((tendsto_const_nhds (x := slopeCost p l b C)).mul
    (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))).add ((h.speed_limit ha).const_mul (compositionLip p b C l))

theorem speed_error_nn (hr : 0 ≤ r) : 0 ≤ speedError p l b C a r :=
  add_nonneg (mul_nonneg h.linear_pos.le hr)
    (mul_nonneg (compositionLip_nonneg _ _ _ _) (norm_nonneg _))

theorem projected_slow (hw : w ∈ fieldRegion K b e) (x : X) :
    ‖projectedD h n p.R.f e w (pt 0 x)‖ ≤ compositionLip p b C l*‖x‖ := by
  have hi := compositionD_lower h.order h.length h.alg h.budget.scalar.1 h.jets
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩ hw (pt 0 x)
  rw [obs_self,lower_self,pt_slow_norm] at hi
  exact (norm_P_le _ _).trans hi

theorem speed_error_two (hw : w ∈ fieldRegion K b e) (he : e ∈ Ioc 0 p.b)
    (hx : |t| ≤ p.d) (hv : |v| ≤ 2*p.b) (he' : e ≤ r) (hr : ‖w-flatPair t v‖ ≤ r)
    (hz : ‖v₀.snd-flat (-e)‖ ≤ e*speedBound p l b C a D₀) :
    ‖projectedD h n p.R.f e w v₀-P n (fu p.R (t,v,0) • v₀.fst + fv p.R (t,v,0) • flat (-e))‖ ≤
      (slopeCost p l b C*r + compositionLip p b C l*speedBound p l b C a D₀)*(‖v₀.fst‖+e) := by
  have hi := h.fast_linear (n := n) hw ((abs_of_pos he.1).trans_le he.2) hx hv
    ((abs_of_pos he.1).trans_le he') hr (pt v₀.fst (flat (-e)))
  rw [pt_fst,pt_snd,norm_flat,abs_neg,abs_of_pos he.1] at hi
  have hh := (h.projected_slow (n := n) hw (v₀.snd-flat (-e))).trans
    (mul_le_mul_of_nonneg_left hz (compositionLip_nonneg _ _ _ _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (projectedD h n p.R.f e w
    (pt v₀.fst (flat (-e)))) _).trans ?_
  rw [← map_sub,show v₀-pt v₀.fst (flat (-e)) = pt 0 (v₀.snd-flat (-e)) from
    pt_ext (sub_self _) rfl]
  linarith only [hi,hh,mul_nonneg (mul_nonneg (compositionLip_nonneg p b C l)
    (show 0 ≤ speedBound p l b C a D₀ from norm_nonneg _)) (norm_nonneg v₀.fst)]

theorem speed_error (hw : w ∈ fieldRegion K b e) (he : e ∈ Ioc 0 p.b)
    (hx : |t| ≤ p.d) (hv : |v| ≤ 2*p.b) (he' : e ≤ r) (hr : ‖w-flatPair t v‖ ≤ r)
    (hz : ‖v₀.snd-flat (-e)‖ ≤ e*speedBound p l b C a r) :
    ‖projectedD h n p.R.f e w v₀-P n (fu p.R (t,v,0) • v₀.fst + fv p.R (t,v,0) • flat (-e))‖ ≤
      speedError p l b C a r*(‖v₀.fst‖+e) :=
  h.speed_error_two hw he hx hv he' hr hz

end ForceJets

end FoldManifolds
