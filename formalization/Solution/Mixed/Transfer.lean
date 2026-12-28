module
public import Solution.Mixed.Remote
public import Solution.Dynamics.CutExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transmission of the separated-frequency bound through the nonlinear cutoff
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j k n l : ℕ} {i e t K b C : ℝ} {x y : E} {F : Scalar}

def HighPair (j : ℕ) (x : E) := TailOnly j x.fst ∧ TailOnly j x.snd

theorem TailOnly.cut_diff {u v : X} (h : TailOnly j (u-v)) (hχ : Cutoff p.χ) :
    TailOnly j (cut p u - cut p v) := by
  intro m hm
  have hp : P (m+1) u = P (m+1) v := by
    refine eq_of_coords fun a => ?_
    rw [P_apply,P_apply]
    split
    next ha =>
      exact sub_eq_zero.mp (h a (by unfold keeps pde at ha; omega))
    next => rfl
  have he := congrArg (cut p) hp
  rw [cut_P p hχ,cut_P p hχ] at he
  have hh := congrArg (fun z : X => z m) he
  simp only [P_apply,ite_eq_left (show keeps (m+1) m from .inr (by omega))] at hh
  exact sub_eq_zero.mpr hh

theorem HighPair.cutPoint_diff (h : HighPair j (x-y)) (hχ : Cutoff p.χ) (e t : ℝ) :
    HighPair j (cutPoint p e t x - cutPoint p e t y) := by
  simp only [HighPair,fast_sub,slow_sub] at h
  simp only [HighPair,fast_sub,slow_sub,cutPoint,pt_fst,pt_snd,add_sub_add_left_eq_sub]
  exact ⟨h.1.cut_diff hχ,h.2.cut_diff hχ⟩

theorem LineDerivOn.component {A : E → E →L[ℝ] X} {f : E → X} {S : Set E}
    (h : LineDerivOn f A S) (hc : Convex ℝ S) (hi : i ≤ p.h)
    (hx : x ∈ S) (hy : y ∈ S) {B : ℝ} (hb : ∀ t ∈ S, |lower p i (A t (x-y)) k| ≤ B) :
    |lower p i (f x - f y) k| ≤ B := by
  let u := fun t : ℝ => y + t • (x-y)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ S := hc.add_smul_sub_mem hy hx ht
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => lower p i (f (u t)) k) (f' := fun t => lower p i (A (u t) (x-y)) k)
    (fun t ht => by
      simp only [lower_coord p hi]
      exact ((h y (x-y) t (hm t ht) k).const_mul _).hasDerivWithinAt)
    (fun t ht => (Real.norm_eq_abs _).trans_le (hb _ (hm t ht)))
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [lower_sub p hi,lp.coeFn_sub,Pi.sub_apply,u,one_smul,add_sub_cancel,zero_smul,
    add_zero,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using H

def remoteLip (p : Data) (b C : ℝ) (l k : ℕ) :=
  2 * (remoteScale p k * compositionBound p b C l)

theorem remoteLip_nonneg (p : Data) (b C : ℝ) (l k : ℕ) :
    0 ≤ remoteLip p b C l k :=
  mul_nonneg (by norm_num) (mul_nonneg (remoteScale_pos _ _).le (Real.sqrt_nonneg _))

theorem compositionD_remote (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hf : ScalarBudget (l+1) b C F) (hl : p.h ≤ l)
    (hi : i ∈ Icc (-p.h) p.h) (hx : x ∈ fieldRegion K b e) (hk : 2*k ≤ j)
    (hy : HighPair j y) :
    |lower p i (compositionD hh hL F e x y) k| ≤ remoteLip p b C l k * ‖obs p i y‖ := by
  have H (d : BoxPoint) (hd : ‖d‖ = 1) (w : X) (ht : TailOnly j w)
      (hw : ‖lower p i w‖ ≤ ‖obs p i y‖) :
      |lower p i (mulX p (composeX p (partialScalar F d) e x) w) k| ≤
        remoteScale p k * compositionBound p b C l * ‖obs p i y‖ := by
    have hN := composeX_bound hh hL ha (hf.partial hd) hl hx
    exact (mulX_remote hh hL hi hk ht _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hN (remoteScale_pos _ _).le) hw (norm_nonneg _)
        (mul_nonneg (remoteScale_pos _ _).le ((norm_nonneg _).trans hN)))
  rw [compositionD_apply,lower_add p hi.2,lp.coeFn_add,Pi.add_apply,remoteLip,two_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (H eU norm_eU y.fst hy.1 (WithLp.norm_fst_le _ (obs p i y)))
    (H eV norm_eV y.snd hy.2 (WithLp.norm_snd_le _ (obs p i y))))

def remoteCut (p : Data) (l : ℕ) (b C : ℝ) (k : ℕ) :=
  remoteLip p b C l k * cutConstant p.χ

theorem CutDomain.remote (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Icc (past p e) (last p e)) (hi : i ∈ Icc (-p.h) p.h)
    (hk : 2*k ≤ j) (hz : HighPair j (x-y)) (n : ℕ) :
    |lower p i (cutForce p n e t x - cutForce p n e t y).fst k| ≤
      remoteCut p l b C k * ‖obs p i (x-y)‖ := by
  rw [fast_sub,cutForce_fst,cutForce_fst,← P_sub,lower_P p hi.2,P_apply,remoteCut,mul_assoc]
  split
  next =>
    have hc := fieldRegion_convex (zero_le_one.trans h.alg.1) b e
    have hh := hz.cutPoint_diff h.cutoff e t
    refine ((composition_lines h.order h.length h.alg h.budget.scalar.1 h.jets e).component
      hc hi.2 (h.mem he ht x) (h.mem he ht y) (fun _ hx =>
        compositionD_remote h.order h.length h.alg h.budget.scalar.1 h.jets hi hx hk hh)).trans ?_
    exact mul_le_mul_of_nonneg_left (cutPoint_lipschitz h.cutoff h.scale hi.2 _ _ _ _)
      (remoteLip_nonneg _ _ _ _ _)
  next =>
    rw [abs_zero]
    exact mul_nonneg (remoteLip_nonneg _ _ _ _ _) (mul_nonneg (cutConstant_nonneg _) (norm_nonneg _))


end FoldManifolds
