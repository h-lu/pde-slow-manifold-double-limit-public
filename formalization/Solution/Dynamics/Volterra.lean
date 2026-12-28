module
public import Solution.Dynamics.Duhamel
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exponentially weighted path norm for the Duhamel fixed point
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {l u t K A : ℝ} {p : Data} {F G : Path}

theorem duhamel_distance (p : Data) (e : ℝ) (y : E) (ht : l ≤ t)
    (hf : Continuous F) (hg : Continuous G) {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume l t) (h : ∀ r ∈ Icc l t, ‖F r - G r‖ ≤ b r) :
    ‖duhamel p e l y F t - duhamel p e l y G t‖ ≤ ∫ r in l..t, b r := by
  rw [duhamel,duhamel,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (heatPair_integrable p e t l t hf) (heatPair_integrable p e t l t hg)]
  refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun r hr => ?_) hb
  rw [← heatPair_sub]
  exact (heatPair_norm _ _ _ _).trans (h r (Ioc_subset_Icc_self hr))

def volterraRate (K : ℝ) := 2*(K+1)

def majorant (K A r : ℝ) := A / 2 * Real.exp (volterraRate K*r)

theorem majorant_deriv (K A r : ℝ) :
    HasDerivAt (majorant K A) ((K+1)* (Real.exp (volterraRate K*r)*A)) r := by
  have h := (((hasDerivAt_id' r).const_mul (volterraRate K)).exp).const_mul (A/2)
  convert h using 1
  · rfl
  unfold volterraRate
  ring

theorem duhamel_weighted (p : Data) (e : ℝ) (y : E) (ht : l ≤ t)
    (hf : Continuous F) (hg : Continuous G) (hA : 0 ≤ A)
    (h : ∀ r ∈ Icc l t, ‖F r - G r‖ ≤ K * (Real.exp (volterraRate K*r)*A)) :
    ‖duhamel p e l y F t - duhamel p e l y G t‖ ≤ majorant K A t := by
  let b := fun r => (K+1)*(Real.exp (volterraRate K*r)*A)
  have hi : IntervalIntegrable b volume l t :=
    (show Continuous b by unfold b; fun_prop).intervalIntegrable _ _
  refine (duhamel_distance p e y ht hf hg hi (fun r hr => (h r hr).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => majorant_deriv K A r) hi]
  exact sub_le_self _ (by unfold majorant; positivity)

abbrev OnTime (l u : ℝ) := C(↥(Icc l u), E)

def reweight (a : ℝ) (x : OnTime l u) : OnTime l u :=
  ⟨fun t => Real.exp (a*t.val) • x t,by fun_prop⟩

theorem reweight_cancel (a : ℝ) (x : OnTime l u) : reweight a (reweight (-a) x) = x := by
  ext t
  change Real.exp (a*t.val) • Real.exp (-a*t.val) • x t = _
  rw [smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]

theorem reweight_diff (a : ℝ) (x y : OnTime l u) (t : Icc l u) :
    ‖reweight a x t - reweight a y t‖ = Real.exp (a*t.val)*‖x t - y t‖ := by
  change ‖Real.exp (a*t.val) • x t - Real.exp (a*t.val) • y t‖ = _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem volterra_fixed (T : OnTime l u → OnTime l u)
    (h : ∀ (x y : OnTime l u) (A : ℝ), 0 ≤ A →
      (∀ t : Icc l u, ‖x t-y t‖ ≤ Real.exp (volterraRate K*t.val)*A) →
      ∀ t : Icc l u, ‖T x t - T y t‖ ≤ majorant K A t.val) :
    ∃ x, T x = x := by
  let a := volterraRate K
  let S := fun x => reweight (-a) (T (reweight a x))
  have hs : ContractingWith (1/2) S := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [ContinuousMap.sub_apply]
    have hd := h (reweight a x) (reweight a y) ‖x-y‖ (norm_nonneg _) (fun r => by
      rw [reweight_diff]
      exact mul_le_mul_of_nonneg_left ((x-y).norm_coe_le_norm r) (Real.exp_pos _).le) t
    unfold S
    rw [reweight_diff]
    refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans_eq ?_
    rw [majorant,mul_left_comm,neg_mul,← Real.exp_add]
    simp [a]; ring
  let x := ContractingWith.fixedPoint S hs
  have he : S x = x := hs.fixedPoint_isFixedPt
  refine ⟨reweight a x,?_⟩
  exact (reweight_cancel a (T (reweight a x))).symm.trans (congrArg (reweight a) he)


end FoldManifolds
