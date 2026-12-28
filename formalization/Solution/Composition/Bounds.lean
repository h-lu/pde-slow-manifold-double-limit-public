module
public import Solution.Composition.Differentiate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One Lipschitz constant on the entire multiplier range
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K C b e s : ℝ} {F : Scalar} {l : ℕ} {x y : E}

theorem LineDerivOn.lower_bound {A : E → E →L[ℝ] X} {f : E → X} {S : Set E}
    (h : LineDerivOn f A S) (hc : Convex ℝ S) (hs : s ≤ p.h)
    (hx : x ∈ S) (hy : y ∈ S) {B : ℝ} (hb : ∀ t ∈ S, ‖lower p s (A t (y-x))‖ ≤ B) :
    ‖lower p s (f y - f x)‖ ≤ B := by
  let u := fun t : ℝ => x + t • (y-x)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ S := hc.add_smul_sub_mem hx hy ht
  have H := coord_deriv_norm (f := fun t => lower p s (f (u t)))
    (g := fun t => lower p s (A (u t) (y-x)))
    (fun t ht j => by
      simp only [lower_coord p hs]
      exact (h x (y-x) t (hm t ht) j).const_mul _)
    (fun t ht => hb _ (hm t ht))
  simpa only [lower_sub p hs,u,one_smul,zero_smul,add_zero,add_sub_cancel] using H

theorem lower_add (p : Data) (hs : s ≤ p.h) (u v : X) :
    lower p s (u+v) = lower p s u + lower p s v :=
  eq_of_coords fun j => by simp [lower_coord p hs,mul_add]

def compositionBound (p : Data) (b C : ℝ) (l : ℕ) :=
  Real.sqrt (compCost p C (2*b^2) l p.h)

def compositionLip (p : Data) (b C : ℝ) (l : ℕ) :=
  2 * (productScale p * compositionBound p b C l)

theorem compositionLip_nonneg (p : Data) (b C : ℝ) (l : ℕ) :
    0 ≤ compositionLip p b C l :=
  mul_nonneg (by norm_num) (mul_nonneg (productScale_nonneg _) (Real.sqrt_nonneg _))

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
include hh hL ha

theorem composeX_bound (hf : ScalarBudget l b C F) (hl : p.h ≤ l) (hx : x ∈ fieldRegion K b e) :
    ‖composeX p F e x‖ ≤ compositionBound p b C l :=
  Real.le_sqrt_of_sq_le ((fieldRegion_box hx).mode_bound hh hL ha hf hl
    (fieldRegion_size ha.1 hx)).2

theorem compositionD_lower (hf : ScalarBudget (l+1) b C F) (hl : p.h ≤ l)
    (hs : s ∈ Icc (-p.h) p.h) (hx : x ∈ fieldRegion K b e) (v : E) :
    ‖lower p s (compositionD hh hL F e x v)‖ ≤ compositionLip p b C l * ‖obs p s v‖ := by
  have H (d : BoxPoint) (hd : ‖d‖ = 1) (w : X) (hw : ‖lower p s w‖ ≤ ‖obs p s v‖) :
      ‖lower p s (mulX p (composeX p (partialScalar F d) e x) w)‖ ≤
        productScale p * compositionBound p b C l * ‖obs p s v‖ := by
    have hN := composeX_bound hh hL ha (hf.partial hd) hl hx
    exact (mulX_lower hh hL hs _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hN (productScale_nonneg p)) hw (norm_nonneg _)
        (mul_nonneg (productScale_nonneg p) ((norm_nonneg _).trans hN)))
  rw [compositionD_apply,lower_add p hs.2,compositionLip,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (H eU norm_eU v.fst (WithLp.norm_fst_le _ (obs p s v)))
    (H eV norm_eV v.snd (WithLp.norm_snd_le _ (obs p s v))))

theorem composeX_lower (hf : ScalarBudget (l+1) b C F) (hl : p.h ≤ l)
    (hs : s ∈ Icc (-p.h) p.h) (hx : x ∈ fieldRegion K b e) (hy : y ∈ fieldRegion K b e) :
    ‖lower p s (composeX p F e x - composeX p F e y)‖ ≤ compositionLip p b C l * ‖obs p s (x-y)‖ :=
  (composition_lines hh hL ha hf hl e).lower_bound
    (fieldRegion_convex (zero_le_one.trans ha.1) _ _) hs.2 hy hx
    (fun _ hz => compositionD_lower hh hL ha hf hl hs hz _)

omit hh hL ha in
@[simp] theorem obs_self (p : Data) (v : E) : obs p p.h v = v := by
  simp only [obs,lower_self]; rfl

theorem composeX_lipschitz (hf : ScalarBudget (l+1) b C F) (hl : p.h ≤ l) (e : ℝ) :
    LipschitzOnWith ⟨compositionLip p b C l,compositionLip_nonneg _ _ _ _⟩
      (composeX p F e) (fieldRegion K b e) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simpa only [dist_eq_norm,lower_self,obs_self] using!
    composeX_lower hh hL ha hf hl (s := p.h) ⟨by linarith,le_rfl⟩ hx hy


end FoldManifolds
