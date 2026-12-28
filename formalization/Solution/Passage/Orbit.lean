module
public import Solution.Passage.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restoration and the physical velocity derivative in the interior
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V c e η l t u : ℝ} {L K : NNReal} {y : ℝ → ℝ}

def testEnd (p : Data) (e : ℝ) := 2*p.b/e

def blockSpeed (p : Data) (A V e : ℝ) (y : ℝ → ℝ) (t : ℝ) :=
  blockForce p A V e t (y t)

structure BlockOrbit (p : Data) (A V e l : ℝ) (y : ℝ → ℝ) : Prop where
  left : l ∈ Icc (-1) 0
  start : y 0 = ai p e
  ode : ∀ t ∈ Icc l (testEnd p e), HasDerivAt y (blockSpeed p A V e y t) t

theorem clock_on_test (_hb : 0 < p.b) (he : 0 < e)
    (ht : t ∈ Icc 0 (testEnd p e)) : |clock p e t| ≤ p.b := by
  have ht' := (le_div_iff₀ he).mp ht.2
  unfold clock
  exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg he.le ht.1]⟩

theorem speed_deriv {v : ℝ}
    (hf : ContDiffAt ℝ 1 p.R.f (y t,clock p e t,e)) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => p.R.f (y s,clock p e s,e))
      (fu p.R (y t,clock p e t,e)*v - e*fv p.R (y t,clock p e t,e)) t := by
  have hd : HasDerivAt (clock p e) (-e) t := by
    simpa using! ((hasDerivAt_id' t).const_mul e).const_sub p.b
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (f := fun s => (y s,clock p e s,e)) (hy.prodMk (hd.prodMk (hasDerivAt_const t _)))
  rw [show (v,-e,(0:ℝ)) = v • eU - e • eV by simp [eU,eV],map_sub,map_smul,map_smul] at h
  simpa only [fu,fv,smul_eq_mul,mul_comm v] using! h

theorem BlockOrbit.cont (hy : BlockOrbit p A V e l y) : ContinuousOn y (Icc l (testEnd p e)) :=
  fun t ht => (hy.ode t ht).continuousAt.continuousWithinAt

theorem BlockOrbit.restore (hy : BlockOrbit p A V e l y) (ht : t ∈ Icc l (testEnd p e))
    (ha : |y t| ≤ A) (hv : |clock p e t| ≤ V) :
    HasDerivAt y (p.R.f (y t,clock p e t,e)) t := by
  simpa only [blockSpeed,blockForce,truncateAt_eq (abs_le.mp ha),truncateAt_eq (abs_le.mp hv)]
    using hy.ode _ ht

theorem ScalarControl.block_cont (h : ScalarControl p A V c η L K) (he : e ∈ Icc (-η) η)
    (hy : BlockOrbit p A V e l y) :
    ContinuousOn (blockSpeed p A V e y) (Icc l (testEnd p e)) := by
  have hc : Continuous (clock p e) := continuous_const.sub (continuous_const.mul continuous_id')
  exact h.lipschitz.continuousOn.comp
    (((truncateAt_lipschitz A).continuous.comp_continuousOn hy.cont).prodMk
      (((truncateAt_lipschitz V).continuous.comp hc).continuousOn.prodMk continuousOn_const))
    fun t _ => h.point he t _

theorem ScalarControl.speed_positive (h : ScalarControl p A V c η L K)
    (he : e ∈ Ioc 0 η) (hy : BlockOrbit p A V e l y)
    (ht : t ∈ Icc 0 (testEnd p e)) (ha : |y t| < A) (hs : blockSpeed p A V e y t = e*c) :
    ∀ᶠ s in 𝓝[>] t, blockSpeed p A V e y t < blockSpeed p A V e y s := by
  have ht' : t ∈ Icc l (testEnd p e) := ⟨hy.left.2.trans ht.1,ht.2⟩
  have hv := (clock_on_test h.sections.1 he.1 ht).trans_lt h.vertical
  have hg := h.test e ⟨by linarith [he.1,h.small],he.2⟩ _ (abs_le.mp ha.le) _ (abs_le.mp hv.le)
  have ha' := abs_le.mp ha.le
  have hv' := abs_le.mp hv.le
  have hd := hy.ode t ht'
  rw [hs] at hd
  have hd' := speed_deriv hg.1 hd
  have h₀ : p.R.f (y t,clock p e t,e) = e*c := by
    simpa only [blockSpeed,blockForce,truncateAt_eq ha',truncateAt_eq hv'] using hs
  have hp := mul_pos he.1 (hg.2.1 h₀)
  apply hasDeriv_pos_right (hd'.congr_of_eventuallyEq ?_) (by linarith)
  have hc : Continuous (clock p e) := continuous_const.sub (continuous_const.mul continuous_id')
  filter_upwards [hd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (abs_lt.mp ha)),
    hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (abs_lt.mp hv))] with s h₁ h₂
  simp only [blockSpeed,blockForce,truncateAt_eq (Ioo_subset_Icc_self (show y s ∈ Ioo (-A) A from h₁)),
    truncateAt_eq (Ioo_subset_Icc_self (show clock p e s ∈ Ioo (-V) V from h₂))]


end FoldManifolds
