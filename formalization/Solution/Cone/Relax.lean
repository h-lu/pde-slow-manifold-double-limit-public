module
public import Solution.Cone.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxation of the fast equation toward a constant velocity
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
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

theorem Diffusion.barrier {m : ℝ → ℝ} (h : Diffusion ν τ u f g)
    (ha : 0 ≤ a) (hν : ∀ j, a ≤ ν j) (hm : TimeCurve τ u m m') (h₀ : ‖f τ‖ < m τ)
    (hg : ∀ t ∈ Icc τ u, ‖f t‖ ≤ m t → ‖g t‖ ≤ a*m t+m' t)
    (ht : t ∈ Icc τ u) : ‖f t‖ < m t := by
  have hc := (h.cont.norm.sub hm.value).mono (Icc_subset_Icc_right ht.2)
  by_contra! hh
  obtain ⟨s,hs,hf⟩ := exists_first hc (sub_neg.mpr h₀) (sub_nonneg.mpr hh) ht.1
  have hu := hs.2.trans ht.2
  have hi := (h.restrict le_rfl hs.1.le hu).under ha hν (hm.restrict le_rfl hu) h₀
    (fun r hr => hg _ (Icc_subset_Icc_right hu hr) (sub_nonpos.mp (hf.closed_le hr)))
    (right_mem_Icc.mpr hs.1.le)
  exact (sub_neg.mpr hi).ne hf.2.1

theorem Diffusion.relax (h : Diffusion ν τ u f g) (hd : 0 < d) (hν : ∀ j, 2*d ≤ ν j)
    (h₀ : ‖f τ‖ < R) (hH : 0 ≤ H)
    (hg : ∀ t ∈ Icc τ u, ‖g t‖ ≤ d*‖f t‖+d*H)
    (ht : t ∈ Icc τ u) : ‖f t‖ < R*Real.exp (-d*(t-τ))+H := by
  let m := fun t : ℝ => R*Real.exp (-d*(t-τ))+H
  let m' := fun t : ℝ => -d*(R*Real.exp (-d*(t-τ)))
  have hm : TimeCurve τ u m m' := by
    refine ⟨by unfold m; fun_prop,by unfold m'; fun_prop,fun s _ => ?_⟩
    unfold m m'
    convert (((((hasDerivAt_id' s).sub_const τ).const_mul (-d)).exp).const_mul R).add_const H using 1
    ring
  refine h.barrier (by positivity) hν hm (by simpa [m] using (h₀.trans_le (le_add_of_nonneg_right hH))) (fun s hs hx => (hg s hs).trans ?_) ht
  dsimp only [m,m'] at hx ⊢
  linarith only [mul_le_mul_of_nonneg_left hx hd.le]

theorem decay_after_age (ha : 0 < a) (hd : 0 < d) (hR : 0 ≤ R) (hH : 0 < H) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t, a ≤ e*t → R*Real.exp (-d*t) < H*e := by
  have hc := mul_pos hd ha
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  have hh := (hl.const_mul R).eventually (gt_mem_nhds (show R*0 < H*(d*a) from by
    rw [mul_zero]; exact mul_pos hH hc))
  filter_upwards [self_mem_nhdsWithin,hh] with e he he'
  change 0 < e at he
  simp only [Function.comp_apply,pow_one] at he'
  intro t ht
  have hi : d*a*e⁻¹ ≤ d*t := by
    rw [← div_eq_mul_inv,div_le_iff₀ he]
    linarith only [mul_le_mul_of_nonneg_left ‹a ≤ e*t› hd.le]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_mul d t).trans_le (neg_le_neg hi))) hR).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ hc.le
  convert mul_lt_mul_of_pos_right he' he using 1
  · field_simp
  · ring

theorem Diffusion.offset (h : Diffusion (μ p) τ u f g) (c : ℝ) :
    Diffusion (μ p) τ u (fun t => f t - flat c) g := by
  refine ⟨h.order,h.cont.sub continuousOn_const,h.load,fun t ht j => ?_⟩
  simp only [lp.coeFn_sub,Pi.sub_apply]
  convert (h.ode t ht j).sub_const (flat c j) using 1
  by_cases hj : j = 0 <;> simp [flat_apply,hj]

end FoldManifolds
