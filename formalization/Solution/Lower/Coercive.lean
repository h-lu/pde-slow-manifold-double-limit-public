module
public import Solution.Frequency.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coercivity of every finite homogeneous lift below the starting dimension
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

theorem weighted_coordinates (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : X}
    (hh : ∀ i, a*|x i| ≤ b*|y i|) : a*‖x‖ ≤ b*‖y‖ := by
  have hi : ‖a • x‖ ≤ ‖b • y‖ := by
    apply norm_le_of_coords
    intro i
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact hh i
  rwa [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at hi

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem flat_time (ht : t ∈ Icc τ T) (v : D) :
    (flatLift p n e τ A k t v).snd 0 = v.fst*(-e) := by
  simp only [flatLift,WithLp.add_snd,WithLp.smul_snd,lp.coeFn_add,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,missing_snd,homVelocity,singlePair_snd,
    g.mean_slow _ ht,ext_zero_apply,ite_self,add_zero]

theorem flat_label (ht : t ∈ Icc τ T) (v : D) (hm : 0 < m) :
    (flatLift p n e τ A k t v).snd m =
      if keeps n m then ext v.snd m * waveSlow p n e τ A k m t else ext v.snd m := by
  simp only [flatLift,WithLp.add_snd,WithLp.smul_snd,lp.coeFn_add,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,missing_snd,homVelocity,(singlePair_zero hm.ne' _ _).2,
    mul_zero,zero_add]
  by_cases hk : keeps n m
  · rw [ite_eq_left hk,ite_eq_left hk,add_zero,(g.frequency _ hm hk ht).2]
  rw [ite_eq_right hk,ite_eq_right hk,(g.outside _ hk ht).2,zero_add]

variable (h : TurnBudget p l b C M N D₀ H L B e j U)
include h

theorem ratio_size (ht : t ∈ Icc τ T) (m : ℕ) :
    |lowRatio p n e τ A k t m| ≤ U^2 := by
  have hu := h.pos
  unfold lowRatio
  split
  · rw [abs_div,abs_neg,abs_of_pos g.small.1,div_eq_mul_inv,sq]
    exact mul_le_mul ((g.speed ht).trans (by linarith [h.speed])) h.inverse
      (inv_pos.mpr g.small.1).le hu.le
  split
  next hk =>
    have hi : 1 ≤ Real.exp (4*p.b*waveDrag p C) :=
      Real.one_le_exp_iff.mpr (by have := g.entry; have := g.drag; positivity)
    exact (g.ratio_cap hk ht).trans ((le_add_of_nonneg_right zero_le_one).trans
      ((le_mul_of_one_le_right g.line_pos.le hi).trans (h.line.trans h.sq)))
  rw [abs_zero]; positivity

theorem slow_control (ht : t ∈ Icc τ T) (hm : 0 < m) (hk : keeps n m) (hm' : m ≤ j-1) :
    attenuation e (μ p (j-1)) (t-τ) ≤ U*|waveSlow p n e τ A k m t| := by
  have hh := g.harmonic hm hk
  have ha : Real.exp (4*p.b*waveDrag p C) ≤ U := by
    refine le_trans ?_ (((div_le_iff₀ g.small.1).mp h.slow).trans (mul_le_of_le_one_right h.pos.le g.one))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (μ_nonneg _ _))
      (by have := g.entry; positivity))
  rw [abs_of_pos (hh.pos ht)]
  refine le_trans ?_ (mul_le_mul ha (hh.uniform ht (g.age ht)).1
    (mul_nonneg (Real.exp_pos _).le (attenuation_pos _ _ _).le) h.pos.le)
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  exact fade_anti (mul_le_mul_of_nonneg_left (μ_mono p hm') g.small.1.le) (sub_nonneg.mpr ht.1)

theorem flat_control (ht : t ∈ Icc τ T) (hn : n ∈ Ioc 0 j) (v : D) :
    attenuation e (μ p (j-1)) (t-τ) * (|v.fst|+‖v.snd‖) ≤
      2*U*‖flatLift p n e τ A k t v‖ := by
  let x := flatLift p n e τ A k t v
  let a := attenuation e (μ p (j-1)) (t-τ)
  have ha : 0 < a := attenuation_pos _ _ _
  have hl : a ≤ 1 := fade_le_one (mul_nonneg g.small.1.le (μ_nonneg _ _)) (sub_nonneg.mpr ht.1)
  have hu := h.pos
  have hh : 1 ≤ U := le_trans (by norm_num) h.large
  have h₀ : a*|v.fst| ≤ U*‖x‖ := by
    have hi : |v.fst*(-e)| ≤ ‖x‖ :=
      (g.flat_time ht v).symm ▸ (coord_le x.snd 0).trans (WithLp.norm_snd_le _ x)
    rw [abs_mul,abs_neg,abs_of_pos g.small.1] at hi
    have he : |v.fst| ≤ e⁻¹*‖x‖ :=
      (le_inv_mul_iff₀ g.small.1).mpr ((mul_comm _ _).trans_le hi)
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans
      (he.trans (mul_le_mul_of_nonneg_right h.inverse (norm_nonneg _)))
  rw [mul_add,two_mul,add_mul]
  refine add_le_add h₀ (le_trans ?_ (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ x) hu.le))
  rw [← norm_ext v.snd]
  apply weighted_coordinates ha.le hu.le
  intro m
  obtain rfl|hm := m.eq_zero_or_pos
  · rw [ext_zero_apply,abs_zero,mul_zero]; exact mul_nonneg hu.le (abs_nonneg _)
  unfold x
  rw [g.flat_label ht v hm]
  split
  next hk =>
    have h₁ : m ≤ j-1 := by have := hn.1; have := hn.2; unfold keeps pde at hk; omega
    rw [abs_mul,mul_left_comm U]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
      (g.slow_control h ht hm hk h₁) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right (hl.trans hh) (abs_nonneg _)

end WaveLaunch

end FoldManifolds

