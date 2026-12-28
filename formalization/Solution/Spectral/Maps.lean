module
public import Solution.Spectral.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous linear coordinate maps on labels, fields and pairs
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

def extLI : W →ₗᵢ[ℝ] X where
  toFun := ext
  map_add' x y := eq_of_coords fun j => by cases j <;> simp
  map_smul' c x := eq_of_coords fun j => by cases j <;> simp
  norm_map' := norm_ext

def flatLI : ℝ →ₗᵢ[ℝ] X where
  toFun := flat
  map_add' x y := eq_of_coords fun j => by cases j <;> simp
  map_smul' c x := eq_of_coords fun j => by cases j <;> simp
  norm_map' x := by simp [Real.norm_eq_abs]

def projectionCL (n : ℕ) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := P n
      map_add' := fun x y => eq_of_coords fun j => by
        by_cases h : keeps n j <;> simp [P_apply,h]
      map_smul' := fun c x => eq_of_coords fun j => by
        by_cases h : keeps n j <;> simp [P_apply,h] }
    1 (fun x => by rw [one_mul]; exact norm_P_le n x)

def tailCL : X →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := tail
      map_add' := fun x y => eq_of_coords fun j => by simp
      map_smul' := fun c x => eq_of_coords fun j => by simp }
    1 (fun x => by rw [one_mul]; exact norm_tail_le x)

def clipCL (n : ℕ) : W →L[ℝ] W := tailCL ∘L projectionCL n ∘L extLI.toContinuousLinearMap

def coeffCL (j : ℕ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact coord_le x j)

@[simp] theorem extLI_apply (w : W) : extLI w = ext w := rfl
@[simp] theorem flatLI_apply (b : ℝ) : flatLI b = flat b := rfl
@[simp] theorem projectionCL_apply (n : ℕ) (u : X) : projectionCL n u = P n u := rfl
@[simp] theorem tailCL_apply (u : X) : tailCL u = tail u := rfl
@[simp] theorem clipCL_apply (n : ℕ) (w : W) : clipCL n w = clip n w := rfl
@[simp] theorem coeffCL_apply (j : ℕ) (u : X) : coeffCL j u = u j := rfl

theorem projection_comp (n k : ℕ) (u : X) : P n (P k u) = P k (P n u) :=
  eq_of_coords fun j => by by_cases hn : keeps n j <;> by_cases hk : keeps k j <;>
    simp [P_apply, hn, hk]

theorem P_sub (n : ℕ) (u v : X) : P n (u-v) = P n u - P n v := (projectionCL n).map_sub u v
theorem P_add (n : ℕ) (u v : X) : P n (u+v) = P n u + P n v := (projectionCL n).map_add u v

theorem Q_vOf (b : ℝ) (w : W) : Q (vOf b w) = ext w := by rw [← ext_tail,tail_vOf]

theorem ext_clip (n : ℕ) (w : W) : ext (clip n w) = P n (ext w) := by
  apply eq_of_coords
  intro j
  cases j <;> simp [clip_apply,P_apply]

theorem clip_sub (n : ℕ) (v w : W) : clip n (v-w) = clip n v - clip n w :=
  (clipCL n).map_sub v w

theorem clip_add (n : ℕ) (v w : W) : clip n (v+w) = clip n v + clip n w :=
  (clipCL n).map_add v w

theorem clip_orth (n : ℕ) (w : W) : clip n (w - clip n w) = 0 := by
  rw [clip_sub,clip_idem,sub_self]

def parLabel : W →L[ℝ] D :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ ℝ W

def parTime : ℝ →L[ℝ] D :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ ℝ W

def ptFast : X →L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ X X

def ptSlow : X →L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ X X

@[simp] theorem parLabel_apply (w : W) : parLabel w = par 0 w := rfl
@[simp] theorem parTime_apply (t : ℝ) : parTime t = par t 0 := rfl
@[simp] theorem ptFast_apply (u : X) : ptFast u = pt u 0 := rfl
@[simp] theorem ptSlow_apply (v : X) : ptSlow v = pt 0 v := rfl

@[simp] theorem par_fst (t : ℝ) (w : W) : (par t w).fst = t := rfl
@[simp] theorem par_snd (t : ℝ) (w : W) : (par t w).snd = w := rfl
@[simp] theorem pt_fst (u v : X) : (pt u v).fst = u := rfl
@[simp] theorem pt_snd (u v : X) : (pt u v).snd = v := rfl
@[simp] theorem par_norm (w : W) : ‖par 0 w‖ = ‖w‖ := by simp [WithLp.prod_norm_eq_of_L2]
@[simp] theorem time_norm (t : ℝ) : ‖par t 0‖ = |t| := by
  simp [WithLp.prod_norm_eq_of_L2,Real.norm_eq_abs,Real.sqrt_sq_eq_abs]
@[simp] theorem pt_slow_norm (u : X) : ‖pt 0 u‖ = ‖u‖ := by simp [WithLp.prod_norm_eq_of_L2]
@[simp] theorem pt_fast_norm (u : X) : ‖pt u 0‖ = ‖u‖ := by simp [WithLp.prod_norm_eq_of_L2]

theorem par_ext {x y : D} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).injective (Prod.ext h₁ h₂)

theorem pt_ext {x y : E} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).injective (Prod.ext h₁ h₂)

theorem par_add (t s : ℝ) (v w : W) : par t v + par s w = par (t+s) (v+w) := rfl
theorem par_sub (t s : ℝ) (v w : W) : par t v - par s w = par (t-s) (v-w) := rfl
theorem pt_add (u v u' v' : X) : pt u v + pt u' v' = pt (u+u') (v+v') := rfl
theorem pt_sub (u v u' v' : X) : pt u v - pt u' v' = pt (u-u') (v-v') := rfl

def parFluctuation : W →L[ℝ] D := parLabel.comp extLI.toContinuousLinearMap

theorem parFluctuation_le : ‖parFluctuation‖ ≤ 1 :=
  parFluctuation.opNorm_le_bound zero_le_one fun w => by
    change ‖par 0 (ext w)‖ ≤ _
    rw [par_norm,norm_ext,one_mul]

theorem base_parameter_deriv (a b : ℝ) (z : W) :
    HasFDerivAt (fun w => par a (vOf b w)) parFluctuation z := by
  have he : (fun w => par a (vOf b w)) = fun w => par a (flat b) + parFluctuation w := by
    funext w
    change _ = par a (flat b) + par 0 (ext w)
    rw [par_add, add_zero]
    rfl
  rw [he]
  exact parFluctuation.hasFDerivAt.const_add _

end FoldManifolds
