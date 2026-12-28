module
public import Solution.Paths.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuation from the identity with a uniform inverse estimate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {T : B → B} {U L θ : ℝ} {x y : B}


def resolventMap (T : B → B) (θ : ℝ) (x : B) := x - θ • T x

structure ResolventBound (T : B → B) (U : ℝ) : Prop where
  pos : 0 < U
  lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖
  bound : ∀ θ ∈ Icc (0:ℝ) 1, ∀ x y,
    ‖x - y‖ ≤ U * ‖resolventMap T θ x - resolventMap T θ y‖

namespace ResolventBound

theorem injective (h : ResolventBound T U) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Function.Injective (resolventMap T θ) := by
  intro x y he
  have hl := h.bound θ hθ x y
  rw [he,sub_self,norm_zero,mul_zero] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)

theorem unique (h : ResolventBound T U) (hx : T x = x) (hy : T y = y) : x = y := by
  apply h.injective (right_mem_Icc.mpr zero_le_one)
  simp [resolventMap,hx,hy]

variable [CompleteSpace B]

theorem bijective (h : ResolventBound T U) :
    Function.Bijective (resolventMap T 1) := by
  obtain ⟨L,hL,hl⟩ := h.lip
  obtain ⟨m,hm⟩ := exists_nat_gt (2*U*L)
  have hU := h.pos
  have hm' : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have hi : U * ((m:ℝ)⁻¹ * L) ≤ 1/2 := by
    rw [inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ hm' (by norm_num : (0:ℝ) < 2)]
    linarith
  have hall (i : ℕ) (hi' : i ≤ m) : Function.Bijective (resolventMap T (i/m)) := by
    induction i with
    | zero =>
      simp [resolventMap,Function.Bijective,Function.Injective,Function.Surjective]
    | succ i ih =>
      have him := Nat.le_of_succ_le hi'
      have ht : (i:ℝ)/m ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hm').mpr (by exact_mod_cast him)⟩
      have ht' : ((i+1:ℕ):ℝ)/m ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hm').mpr (by exact_mod_cast hi')⟩
      let F := Equiv.ofBijective _ (ih him)
      refine ⟨h.injective ht',fun v => ?_⟩
      let G := fun x => F.symm (v + (m:ℝ)⁻¹ • T x)
      have hG (x : B) : resolventMap T (i/m) (G x) = v + (m:ℝ)⁻¹ • T x :=
        F.apply_symm_apply _
      have hc : ContractingWith (1/2) G := by
        refine ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_⟩
        refine (h.bound _ ht (G x) (G y)).trans ?_
        rw [hG,hG,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hm')]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hl x y) (by positivity)) hU.le).trans ?_
        rw [← mul_assoc _ L,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simpa using hi) (norm_nonneg _)
      let x := ContractingWith.fixedPoint G hc
      have hx : G x = x := hc.fixedPoint_isFixedPt
      have he := hG x
      rw [hx,resolventMap] at he
      refine ⟨x,?_⟩
      rw [resolventMap,Nat.cast_succ,add_div,one_div,add_smul,← sub_sub,he,
        add_sub_cancel_right]
  simpa only [div_self hm'.ne'] using hall m le_rfl

theorem exists_fixed (h : ResolventBound T U) : ∃! x, T x = x := by
  obtain ⟨x,hx⟩ := h.bijective.surjective 0
  rw [resolventMap,one_smul,sub_eq_zero] at hx
  exact ⟨x,hx.symm,fun _ hy => h.unique hy hx.symm⟩

end ResolventBound


theorem ResolventBound.derivative (h : ResolventBound T U) (hx : DifferentiableAt ℝ T x) :
    ResolventBound (fderiv ℝ T x) U := by
  let D := fderiv ℝ T x
  refine ⟨h.pos,⟨‖D‖,norm_nonneg _,lipschitzWith_iff_norm_sub_le.mp D.lipschitzWith⟩,
    fun θ hθ y z => ?_⟩
  let v := y - z
  let f := fun t : ℝ => x + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hg : HasFDerivAt (resolventMap T θ)
      (ContinuousLinearMap.id ℝ B - θ • D) (f 0) := by
    rw [show f 0 = x by simp [f]]
    exact (hasFDerivAt_id _).sub (hx.hasFDerivAt.const_smul θ)
  have h₀ := hf.tendsto_slope_zero_right.norm
  have h₁ := ((hg.comp_hasDerivAt 0 hf).tendsto_slope_zero_right.norm).const_mul U
  have h₂ := le_of_tendsto_of_tendsto h₀ h₁ (Eventually.of_forall fun t => by
    simp only [Function.comp_apply,norm_smul]
    exact (mul_le_mul_of_nonneg_left (h.bound _ hθ _ _) (norm_nonneg t⁻¹)).trans_eq
      (mul_left_comm _ _ _))
  change ‖y-z‖ ≤ U * ‖y-z-θ • D (y-z)‖ at h₂
  rw [map_sub,smul_sub,sub_sub_sub_comm] at h₂
  exact h₂

theorem ResolventBound.invertible [CompleteSpace B] (h : ResolventBound T U)
    (hx : DifferentiableAt ℝ T x) : (1 - fderiv ℝ T x).IsInvertible := by
  have hb : Function.Bijective (⇑(1 - fderiv ℝ T x : B →L[ℝ] B)) := by
    have he : (⇑(1 - fderiv ℝ T x : B →L[ℝ] B)) = resolventMap (fderiv ℝ T x) 1 := by
      funext v
      simp [resolventMap]
    rw [he]
    exact (h.derivative hx).bijective
  exact ⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr hb.injective) (LinearMap.range_eq_top.mpr hb.surjective), rfl⟩



section Smooth

variable [CompleteSpace V] [CompleteSpace B] {x : V} {u : V → B} {T : V → B → B}

theorem resolvent_contDiffAt (hf : ContDiffAt ℝ 1 (Function.uncurry T) (x,u x))
    (hu : ∀ᶠ z in 𝓝 x, T z (u z) = u z)
    (hc : ∀ᶠ z in 𝓝 x, ResolventBound (T z) U) :
    ContDiffAt ℝ 1 u x := by
  let F := fun z : V × B => z.2 - T z.1 z.2
  have hF : ContDiffAt ℝ 1 F (x,u x) := contDiffAt_snd.sub hf
  have hd : fderiv ℝ F (x,u x) ∘L ContinuousLinearMap.inr ℝ V B =
      1 - fderiv ℝ (T x) (u x) := by
    have hι : HasFDerivAt (fun y : B => (x,y)) (ContinuousLinearMap.inr ℝ V B) (u x) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have ha := (hF.differentiableAt one_ne_zero).hasFDerivAt.comp (u x) hι
    have ht : DifferentiableAt ℝ (T x) (u x) :=
      (hf.differentiableAt one_ne_zero).comp _ hι.differentiableAt
    exact ha.unique ((hasFDerivAt_id _).sub ht.hasFDerivAt)
  have hi : (fderiv ℝ F (x,u x) ∘L ContinuousLinearMap.inr ℝ V B).IsInvertible :=
    by
      rw [hd]
      have hι : DifferentiableAt ℝ (fun y : B => (x,y)) (u x) :=
        (differentiableAt_const _).prodMk differentiableAt_id
      exact hc.self_of_nhds.invertible ((hf.differentiableAt one_ne_zero).comp _ hι)
  let v := hF.implicitFunction one_ne_zero hi
  have hv : ContDiffAt ℝ 1 v x := hF.contDiffAt_implicitFunction one_ne_zero hi
  have he : ∀ᶠ z in 𝓝 x, F (z,v z) = F (x,u x) :=
    hF.eventually_apply_implicitFunction one_ne_zero hi
  apply hv.congr_of_eventuallyEq
  filter_upwards [he,hu,hc] with z hz hz' hc'
  simp only [F,hu.self_of_nhds,sub_self,sub_eq_zero] at hz
  exact hc'.unique hz' hz.symm

end Smooth


end FoldManifolds
