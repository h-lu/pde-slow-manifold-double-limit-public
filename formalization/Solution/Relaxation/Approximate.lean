module
public import Solution.Relaxation.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A linear comparison path on the early interval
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
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

def relaxAmount (p : Data) (l : ℕ) (b C D₀ : ℝ) :=
  D₀*(b+(1+compositionBound p b C l))

theorem weak_square (hh : 1/2 < p.h) (he : e ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hc : 0 ≤ C) :
    ((e*t)^(exponent p)*b+C*(e*t))^2 ≤ ((b+C)*delay p e)^2*(t+t^2) := by
  let z := Real.sqrt (t+t^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : t ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hi : t^(exponent p) ≤ z := Real.le_sqrt_of_sq_le (exponent_sq hh ht)
  rw [Real.mul_rpow he.1 ht,show t+t^2 = z^2 from (Real.sq_sqrt (by positivity)).symm,
    ← mul_pow]
  refine pow_le_pow_left₀ (by have := he.1; positivity) ?_ _
  rw [add_mul,add_mul,mul_assoc b,mul_assoc C,mul_comm _ b]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (delay_nonneg p he.1)) hb) (mul_le_mul_of_nonneg_left (mul_le_mul
      (delay_linear hh he) hz' ht (delay_nonneg _ he.1)) hc)

namespace ReducedMotion
variable (m : ReducedMotion p n K b u Z) (h : ForceJets p l K b C M)
include m h

theorem square (hr : RootModulus p K b δ D₀) (he : e ∈ Ioc (0:ℝ) 1)
    (hT : e*T ≤ u) (hx : ∀ t ∈ Icc 0 (e*T), ‖Z t-rootState p‖ ≤ δ) :
    SquareModulus T (relaxAmount p l b C D₀ * delay p e) (fastPath (retime e Z)) := by
  intro t ht s hs
  have ht' := retime_mem he.1 hT ht
  have hs' := retime_mem he.1 ht'.2 hs
  have hu := (fieldRegion_box (m.region _ hs')).snd_bound h.alg.1
  have hv := m.heat.weak_change (exponent_linear h.order) (fun _ hw =>
    h.slow_input (m.region _ hw) n) ht' (show e*s ∈ Icc 0 (e*t) from
      ⟨hs'.1,mul_le_mul_of_nonneg_left hs.2 he.1.le⟩)
  rw [← mul_sub] at hv
  have hi := hr.estimate (m.elliptic _ hs') (m.elliptic _ ht')
    (m.region _ hs') (m.region _ ht')
    (hx _ (retime_mem he.1 le_rfl (Icc_subset_Icc_right ht.2 hs))) (hx _ (retime_mem he.1 le_rfl ht))
  have hn := hr.positive
  have hm := sub_nonneg.mpr hs.2
  have hp := he.1
  have hh := hi.trans (mul_le_mul_of_nonneg_left (hv.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _)) hn.le)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [mul_pow,relaxAmount,mul_assoc D₀]
  rw [mul_pow D₀, mul_assoc (D₀^2)]
  exact mul_le_mul_of_nonneg_left (weak_square h.order (Ioc_subset_Icc_self he)
    hm h.budget.1.le (add_nonneg zero_le_one (Real.sqrt_nonneg _))) (sq_nonneg _)

theorem linear (hr : RootModulus p K b δ D₀) (he : e ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ T)
    (hT : e*T ≤ u) (hx : ∀ t ∈ Icc 0 (e*T), ‖Z t-rootState p‖ ≤ δ) (hd : 0 < d) :
    ∃ y : ℝ → X, Diffusion (fun j => μ p j+d) 0 T y
      (fun t => fastInput p n 0 (retime e Z t) + d • fastPath (retime e Z) t) ∧
      y 0 = fastPath (retime e Z) 0 ∧ ∀ t ∈ Icc 0 T,
      ‖y t-fastPath (retime e Z) t‖ ≤ Real.sqrt (relaxCost d)*
        (relaxAmount p l b C D₀ * delay p e) := by
  have hc := m.retimed_cont he.1 hT
  refine relax_elliptic (g := fun t => fastInput p n 0 (retime e Z t)) ht hd
    (fastCL.continuous.comp_continuousOn hc) ?_
    (fun _ hh => m.fast_eq (retime_mem he.1 hT hh)) (m.square h hr he hT hx) ?_
  · exact (projectionCL n).continuous.comp_continuousOn
      ((composeX_lipschitz h.order h.length h.alg h.budget.scalar.1 h.jets 0).continuousOn.comp
        hc (fun _ hh => m.region _ (retime_mem he.1 hT hh)))
  · have hb := h.budget.1
    have hh := hr.positive
    have hu := delay_nonneg p he.1.le
    unfold relaxAmount compositionBound; positivity

end ReducedMotion


end FoldManifolds

