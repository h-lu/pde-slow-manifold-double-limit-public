module
public import Solution.Composition.Multiplier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raising the order by one through the spatial chain rule
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S : Finset ℕ} {F : Scalar} {b C e s a : ℝ} {l : ℕ}
  {u v : ℕ → ℝ}

def partialScalar (F : Scalar) (d : BoxPoint) : Scalar := fun x => fderiv ℝ F x d

theorem ScalarBudget.restrict (h : ScalarBudget (l+1) b C F) : ScalarBudget l b C F :=
  ⟨h.1,fun _ hx => ⟨(h.2 _ hx).1,fun k hk => (h.2 _ hx).2 k (by omega)⟩⟩

theorem ScalarBudget.partial (h : ScalarBudget (l+1) b C F) {d : BoxPoint} (hd : ‖d‖ = 1) :
    ScalarBudget l b C (partialScalar F d) := by
  refine ⟨h.1,fun x hx => ?_⟩
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ F) x := (h.2 _ hx).1.fderiv_right (by simp)
  refine ⟨hc.clm_apply contDiffAt_const,fun j hj => ?_⟩
  apply (norm_iteratedFDeriv_clm_apply_const (c := d) hc (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  rw [hd,one_mul,norm_iteratedFDeriv_fderiv]
  exact (h.2 _ hx).2 _ (Nat.succ_le_succ hj)

theorem pairPolyD_split (p : Data) (S : Finset ℕ) (u v : ℕ → ℝ) (s : ℝ) :
    pairPolyD p S u v s = polyD p S u s • eU + polyD p S v s • eV := by
  simp [pairPolyD,eU,eV,Prod.smul_mk,Prod.mk_add_mk]

def chainTerm (p : Data) (S : Finset ℕ) (F : Scalar) (e : ℝ) (u v : ℕ → ℝ)
    (d : BoxPoint) (c : ℕ → ℝ) (s : ℝ) :=
  evalPoly p S (partialScalar F d) e u v s * polyD p S c s

theorem chain_split (p : Data) (S : Finset ℕ) (F : Scalar) (e : ℝ) (u v : ℕ → ℝ) (s : ℝ) :
    evalPolyD p S F e u v s =
      chainTerm p S F e u v eU u s + chainTerm p S F e u v eV v s := by
  simp only [evalPolyD,pairPolyD_split,map_add,map_smul,smul_eq_mul,chainTerm,evalPoly,
    Function.comp_apply,partialScalar]
  ring

theorem analysisRow_add {B : ℕ → ℝ → ℝ} (hL : 0 < p.L) {g f : ℝ → ℝ}
    (hg : ContinuousOn g (spatial p)) (hf : ContinuousOn f (spatial p))
    (j : ℕ) (hc : Continuous (B j)) :
    analysisRow p B (fun s => g s + f s) j =
      analysisRow p B g j + analysisRow p B f j := by
  simp only [analysisRow,add_mul]
  rw [integralX_add hL (hg.fun_mul hc.continuousOn) (hf.fun_mul hc.continuousOn),add_div]

theorem energySum_add_le (p : Data) (s : ℝ) (r : Finset ℕ) (x y : ℕ → ℝ) :
    energySum p s r (fun j => x j + y j) ≤
      2 * (energySum p s r x + energySum p s r y) := by
  rw [energySum,energySum,energySum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x j - y j)])
    (Real.rpow_pos_of_pos (q_pos _ _) _).le

theorem derivative_cost (p : Data) (s : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    energySum p (s-1) S (fun j => -frequency p j * c j) ≤ energySum p s S c := by
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow,neg_sq,← mul_assoc]
  change ((q p j)^(s-1)*μ p j)*_ ≤ _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hq := q_pos p j
  exact (mul_le_mul_of_nonneg_left (show μ p j ≤ q p j from le_add_of_nonneg_left zero_le_one)
    (Real.rpow_pos_of_pos hq (s-1)).le).trans_eq
      (by rw [Real.rpow_sub_one hq.ne',div_mul_cancel₀ _ hq.ne'])

theorem chain_cost (hL : 0 < p.L) (ha : 1/2 < a) (hs : s-1 ∈ Icc (-a) a)
    (h : ScalarBudget (l+1) b C F) (hp : ValidPolys p S u v e b) {d : BoxPoint} (hd : ‖d‖ = 1)
    (r : Finset ℕ) (c : ℕ → ℝ) :
    energySum p (s-1) r (analysisRow p (sine p) (chainTerm p S F e u v d c)) ≤
      (productScale {p with h := a})^2 *
      energySum p a (interactions S r) (scalarMode p (evalPoly p S (partialScalar F d) e u v)) *
      energySum p s S c := by
  let g := evalPoly p S (partialScalar F d) e u v
  have hc : ContinuousOn g (spatial {p with h := a}) := evalPoly_continuous (h.partial hd) hp
  have hi := odd_multiplier (p := {p with h := a}) ha hL hs hc S r
    (fun j => -frequency p j*c j)
  refine le_trans hi ?_
  exact mul_le_mul_of_nonneg_left (derivative_cost p s S c)
    (mul_nonneg (sq_nonneg _) (energySum_nonneg _ _ _ _))

theorem energySum_step {f f' : ℝ → ℝ} (hL : 0 < p.L)
    (hf : ContinuousOn f (spatial p)) (hf' : ContinuousOn f' (spatial p))
    (hd : ∀ t ∈ spatial p, HasDerivAt f (f' t) t) (r : Finset ℕ) (s : ℝ) :
    energySum p s r (scalarMode p f) = energySum p (s-1) r (scalarMode p f) +
      energySum p (s-1) r (analysisRow p (sine p) f') := by
  rw [energySum,energySum,energySum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hasDerivAt_coefficient p hL hf hf' hd,mul_pow,neg_sq,← mul_add,← one_add_mul]
  change _ = q p j^(s-1)*(q p j * _)
  rw [← mul_assoc,Real.rpow_sub_one (q_pos _ _).ne',div_mul_cancel₀ _ (q_pos _ _).ne']


end FoldManifolds

