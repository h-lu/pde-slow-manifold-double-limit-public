module
public import Solution.Capture.Delay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A diffusion estimate with an integrable nonuniform source
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}

theorem fieldHeat_nn_le (hν : ∀ j, 0 ≤ ν j) (ht : 0 ≤ t) (x : X) : ‖fieldHeat ν t x‖ ≤ ‖x‖ := by
  simpa using fieldHeat_decay le_rfl hν ht x

theorem Diffusion.integrated (h : Diffusion ν τ u f g) (hν : ∀ j, 0 ≤ ν j) (hK : 0 ≤ K)
    (hc : ContinuousOn φ (Icc τ u)) (hg : ∀ s ∈ Icc τ u, ‖g s‖ ≤ φ s + K*‖f s‖)
    (hA : ∀ s ∈ Icc τ u, (∫ x in τ..s, φ x) ≤ A) (ht : t ∈ Icc τ u) :
    ‖f t‖ ≤ Real.exp (K*(t-τ))*(‖f τ‖+A) := by
  refine gronwall_integral hK h.cont.norm (fun s hs => ?_) ht
  have hi := (hc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc
    (μ := volume) hs.1
  have hj := ((h.cont.norm.const_mul K).mono
    (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hb : ‖∫ x in τ..s, fieldHeat ν (s-x) (g x)‖ ≤
      ∫ x in τ..s, φ x+K*‖f x‖ :=
    intervalIntegral.norm_integral_le_of_norm_le hs.1 (Eventually.of_forall fun x hx =>
      (fieldHeat_nn_le hν (sub_nonneg.mpr hx.2) _).trans
        (hg _ (Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self hx)))) (hi.add hj)
  rw [intervalIntegral.integral_add hi hj] at hb
  rw [h.integral hν hs,add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (fieldHeat_nn_le hν (sub_nonneg.mpr hs.1) _)
    (hb.trans (add_le_add (hA _ hs) le_rfl)))

theorem Diffusion.with_area (h : Diffusion ν τ u f g) (hν : ∀ j, 0 ≤ ν j)
    (he : 0 < e) (hK : 0 ≤ K) (hD : 0 ≤ D₀) (hT : e*(u-τ) ≤ T)
    (hc : ContinuousOn φ (Icc τ u))
    (hg : ∀ s ∈ Icc τ u, ‖g s‖ ≤ e*(D₀ + K*φ s + K*‖f s‖))
    (hA : ∀ s ∈ Icc τ u, e*(∫ x in τ..s, φ x) ≤ A) (ht : t ∈ Icc τ u) :
    ‖f t‖ ≤ Real.exp (K*T)*(‖f τ‖+(T*D₀+K*A)) := by
  have hI (s) (hs : s ∈ Icc τ u) :
      (∫ x in τ..s, e*D₀ + (e*K)*φ x) ≤ T*D₀ + K*A := by
    have hi := ((hc.const_mul (e*K)).mono
      (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
    have hh := (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 τ) he.le).trans hT
    linarith only [mul_le_mul_of_nonneg_right hh hD,mul_le_mul_of_nonneg_left (hA _ hs) hK]
  have hh := h.integrated hν (mul_nonneg he.le hK)
    (continuousOn_const.add (hc.const_mul (e*K))) (fun s hs => (hg _ hs).trans_eq
      (by simp only [Pi.add_apply]; ring)) hI ht
  refine hh.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (add_nonneg (norm_nonneg _) ?_))
  · have hi := (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 τ) he.le).trans hT
    linarith only [mul_le_mul_of_nonneg_left hi hK]
  · have hb := hI _ (left_mem_Icc.mpr h.order)
    simpa using hb

end FoldManifolds

