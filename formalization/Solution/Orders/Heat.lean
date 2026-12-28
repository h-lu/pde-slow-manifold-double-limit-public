module
public import Solution.Cone.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform gain of two orders on the omitted rows of a forced heat equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}

theorem Diffusion.observe (h : Diffusion ν τ u f g) (hs : s ≤ p.h) :
    Diffusion ν τ u (lower p s ∘ f) (lower p s ∘ g) := by
  have hc := (lower_lipschitz p hs).continuous
  refine ⟨h.order,hc.comp_continuousOn h.cont,hc.comp_continuousOn h.load,fun t ht j => ?_⟩
  simp only [Function.comp_apply,lower_coord p hs]
  convert (h.ode t ht j).const_mul ((q p j)^((s-p.h)/2)) using 1
  ring

theorem Diffusion.project (h : Diffusion ν τ u f g) (n : ℕ) :
    Diffusion ν τ u (P n ∘ f) (P n ∘ g) := by
  have hc := (projectionCL n).continuous
  refine ⟨h.order,hc.comp_continuousOn h.cont,hc.comp_continuousOn h.load,fun t ht j => ?_⟩
  by_cases hj : keeps n j
  · simp only [Function.comp_apply,P_apply,ite_eq_left hj]
    exact h.ode t ht j
  · simp only [Function.comp_apply,P_apply,ite_eq_right hj,mul_zero,add_zero]
    exact hasDerivAt_const _ _

theorem Diffusion.gapped (h : Diffusion ν τ u f g) (n : ℕ) :
    Diffusion (fun j => if keeps n j then ν n else ν j) τ u
      (fun t => f t-P n (f t)) (fun t => g t-P n (g t)) := by
  refine (h.sub (h.project n)).change_rate fun t _ j => ?_
  by_cases hj : keeps n j
  · right
    simp only [Pi.sub_apply,Function.comp_apply,lp.coeFn_sub,P_apply,ite_eq_left hj,sub_self]
  · exact .inl (ite_eq_right hj).symm

theorem Diffusion.uniform_bound (h : Diffusion ν τ u f g) (hd : 0 < d) (hν : ∀ j, d ≤ ν j)
    (hB : 0 ≤ b) (hf : ∀ r ∈ Icc τ u, ‖g r‖ ≤ b) (ht : t ∈ Icc τ u) :
    ‖f t‖ ≤ ‖f τ‖ + b/d :=
  (h.estimate hd hν hB hf ht).trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd.le) (sub_nonneg.mpr ht.1)))) le_rfl)

theorem Diffusion.omitted (h : Diffusion (fun j => η*μ p j) τ u f g)
    (hL : 0 < p.L) (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n) (hη : 0 < η)
    (hC : 0 ≤ C) (hg : ∀ t ∈ Icc τ u, ‖g t‖ ≤ η*C) (ht : t ∈ Icc τ u) :
    ‖lower p s (f t-P n (f t))‖ ≤ ‖lower p s (f τ-P n (f τ))‖+
      inverseScale p*(n:ℝ)^(s-p.h-2)*C := by
  have hν (j) : η*μ p n ≤ if keeps n j then η*μ p n else η*μ p j := by
    split
    · exact le_rfl
    next hj =>
      exact mul_le_mul_of_nonneg_left (μ_mono p (le_of_not_gt fun h => hj (.inr h))) hη.le
  let W₀ := (q p n)^((s-p.h)/2)
  have hw : 0 < W₀ := Real.rpow_pos_of_pos (q_pos p n) _
  have hm := μ_pos p hL hn
  refine (((h.gapped n).observe hs.2).uniform_bound (mul_pos hη hm) hν
    (show 0 ≤ W₀*(η*C) by positivity) (fun r hr =>
      (lower_tail_estimate p hs.2 (g r) n).trans
        (mul_le_mul_of_nonneg_left (hg _ hr) hw.le)) ht).trans (add_le_add le_rfl ?_)
  rw [show W₀*(η*C)/(η*μ p n) = W₀/μ p n*C by field_simp]
  exact mul_le_mul_of_nonneg_right (two_orders_scale hL hs hn) hC

end FoldManifolds

