module
public import Solution.Rank.Seed
public import Solution.Starter.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short-time comparison of a variation with its starting value
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem stationary_evolution {a u : ℝ} (ha : a ≤ u)
    (hy : ∀ j, y.fst j = μ p j * x.fst j ∧ y.snd j = e*μ p j * x.snd j) :
    Evolution p pde e a u (fun _ => x) (fun _ => y) := by
  refine evolution_of_ode ha continuousOn_const continuousOn_const (by simp [retained]) ?_
  intro t _ j
  simp only [(hy j).1,(hy j).2,neg_mul,neg_add_cancel]
  exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem ForceJets.early_change {V : Path} (h : ForceJets p l K b C M)
    (he : e ∈ Ioc 0 p.b) (hv : VarPath p n e Y 0 V)
    (hi : V (past p e) = x)
    (hy : ∀ j, y.fst j = μ p j * x.fst j ∧ y.snd j = e*μ p j * x.snd j) :
    ‖V 0 - x‖ ≤ Real.exp (forceLip p l b C)*(-past p e) *
      (‖y‖ + forceLip p l b C * ‖x‖) := by
  have ht := past_bounds p h.order e
  have hl : 0 ≤ last p e := div_nonneg (mul_nonneg (by norm_num) h.entry.le) he.1.le
  have hm := h.lip_nonneg
  have hu := (Evolution.restrict hv le_rfl ht.2.le hl).difference
    (stationary_evolution ht.2.le hy)
  have hd := hu.stability he.1.le hm
    (show 0 ≤ ‖y‖ + forceLip p l b C * ‖x‖ by positivity)
    (fun t hr => by
      have hh := h.lipschitz_field he (show t ∈ stepInterval p e from
        ⟨hr.1,hr.2.trans hl⟩) n (Y t) (V t)
      simp only [Pi.sub_apply]
      refine (norm_sub_le _ _).trans ?_
      linarith [mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (V t) x) hm])
    (right_mem_Icc.mpr ht.2.le)
  simp only [Pi.sub_apply,hi,sub_self,norm_zero,zero_add,zero_sub] at hd
  rw [mul_assoc (Real.exp _)]
  exact hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hm (by linarith [ht.1])))
    (mul_nonneg (neg_nonneg.mpr ht.2.le) (by positivity)))

theorem past_estimate (hh : 1/2 < p.h) (e : ℝ) :
    -past p e * (J p e : ℝ)^2 ≤ (J p e : ℝ)⁻¹ := by
  have hj : 1 ≤ (J p e:ℝ) := by exact_mod_cast J_pos p e
  rw [past,neg_neg,← Real.rpow_two,← Real.rpow_add (by linarith : 0 < (J p e:ℝ)),
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hj (by linarith)



def earlyCost (p : Data) (l : ℕ) (b C : ℝ) :=
  Real.exp (forceLip p l b C) *
    (rootFluxLip p + μ p 1 + forceLip p l b C * (rootLip p+1))

namespace RootDomain
variable (hd : RootDomain p δ)
include hd

theorem earlyCost_pos (h : CutDomain p l K b C) : 0 < earlyCost p l b C := by
  have := hd.flux_pos
  have := h.lip_nonneg
  have := μ_nonneg p 1
  have hl := hd.lip
  unfold earlyCost
  positivity

theorem early_diffusion (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (v : W)
    (he : e ∈ Ioc 0 1) (A : ℝ → ℝ) :
    let x := fderiv ℝ (activeSeed p n e A k) w v
    ‖x‖ ≤ (rootLip p+1) * ‖v‖ ∧ ∃ y : E,
      (∀ j, y.fst j = μ p j * x.fst j ∧ y.snd j = e*μ p j * x.snd j) ∧
      ‖y‖ ≤ (rootFluxLip p + μ p (J p e)) * ‖v‖ := by
  dsimp only
  rw [activeSeed_deriv hg hw]
  let a := activeLow p n e v
  let z := activeLow p n e w
  have hz := (activeLow_mem n e hw).1.2
  have ha : ‖a‖ ≤ ‖v‖ := activeLow_norm _ _ _ _
  constructor
  · refine (norm_pt_le _ _).trans ?_
    rw [norm_ext,add_mul,one_mul]
    exact add_le_add ((ContinuousLinearMap.le_of_opNorm_le _
      (hd.derivative_strong hg hz) a).trans
      (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hd.lip))) ha
  refine ⟨pt (fderiv ℝ (baseFlux p n k) z a) (e • slowFlux p e a),fun j =>
    ⟨(hd.derivative_row hg hz a j).symm,?_⟩,(norm_pt_le _ _).trans ?_⟩
  · have hi : low p e a = a := low_idem _ _ _
    rw [pt_snd,pt_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,slowFlux_apply hi,mul_assoc]
  · have hi := hd.flux_derivative hg hz (s := p.h) ⟨by linarith [hd.order],le_rfl⟩ a
    rw [lower_self,lower_self,norm_ext] at hi
    rw [add_mul,norm_smul,Real.norm_of_nonneg he.1.le]
    refine add_le_add (hi.trans (mul_le_mul_of_nonneg_left ha hd.flux_pos.le))
      ((mul_le_of_le_one_left (norm_nonneg _) he.2).trans
        ((diagonal_norm_le (initialRate_bound p e) (ext a)).trans ?_))
    rw [norm_ext]
    exact mul_le_mul_of_nonneg_left ha (μ_nonneg _ _)

theorem early_derivative (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
    (hg : EntranceData p n k) (hf : Starter p n e A k f)
    (hw : ‖w‖ < 2*p.r) (v : W) (hj : (J p e:ℝ)⁻¹ ≤ e) :
    ‖fderiv ℝ (fun z => started p n e f z 0) w v - fderiv ℝ (activeSeed p n e A k) w v‖ ≤
      earlyCost p l b C * e * ‖v‖ := by
  have hi := hf.initial hg hw
  have hv := h.derivative_path he he' (hf.near hw) hi v
  obtain ⟨hx,y,hy,hy'⟩ := hd.early_diffusion hg hw v ⟨he.1,he'⟩ A
  have hu := h.early_change he hv (congrArg (fun g : W →L[ℝ] E => g v) hi.fderiv) hy
  have h₁ := hd.flux_pos
  have h₂ := hd.lip
  have h₃ := h.lip_nonneg
  have h₄ := μ_nonneg p 1
  have h₅ := neg_pos.mpr (past_bounds p h.order e).2
  have hb : 1 ≤ (J p e:ℝ) := by exact_mod_cast J_pos p e
  have hJ : 1 ≤ (J p e:ℝ)^2 := one_le_pow₀ hb
  rw [μ_eq_mul_sq p (J p e)] at hy'
  refine (hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add hy' (mul_le_mul_of_nonneg_left hx h₃)) (by positivity))).trans ?_
  let B := rootFluxLip p + μ p 1 + forceLip p l b C * (rootLip p+1)
  have hk : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ Real.exp (forceLip p l b C)*(-past p e)*((J p e:ℝ)^2 * B*‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_assoc,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold B
      linarith [le_mul_of_one_le_left h₁.le hJ,
        le_mul_of_one_le_left (show 0 ≤ forceLip p l b C*(rootLip p+1) by positivity) hJ]
    _ = earlyCost p l b C * (-past p e * (J p e:ℝ)^2) * ‖v‖ := by unfold earlyCost B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((past_estimate h.order e).trans hj) (hd.earlyCost_pos h.toCutDomain).le) (norm_nonneg _)

end RootDomain


end FoldManifolds
