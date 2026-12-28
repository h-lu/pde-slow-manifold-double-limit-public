module
public import Solution.Relaxation.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elliptic inverse estimate with separate norms for the two source terms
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
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

theorem inverse_weight (hd : 0 < d) (hs : s ∈ Icc (p.h-2) p.h) (j : ℕ) :
    d ≤ (μ p j+d)*((1+d)*(q p j)^((s-p.h)/2)) := by
  have hq := q_pos p j
  have hi : (q p j)⁻¹ ≤ (q p j)^((s-p.h)/2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_q _ _) (by linarith [hs.1])
  have hv := μ_nonneg p j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (by positivity)) (by positivity))
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hq,q]
  nlinarith [sq_nonneg d]

theorem inverse_split (hd : 0 < d) (hs : s ∈ Icc (p.h-2) p.h)
    (he : ∀ j, (μ p j+d)*x j = P n (y+z) j) :
    d*‖x‖ ≤ ‖y‖+(1+d)*‖lower p s z‖ := by
  have hl : ‖d • x‖ ≤ ‖absX y+(1+d) • absX (lower p s z)‖ := by
    apply norm_le_of_coords
    intro j
    simp only [lp.coeFn_smul,lp.coeFn_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,absX_apply,
      lower_coord p hs.2,abs_mul,abs_of_pos hd,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _)]
    refine le_trans ?_ (le_abs_self _)
    have hv := μ_nonneg p j
    have hi := (he j)
    have hc : (μ p j+d)*|x j| ≤ |y j|+|z j| := by
      rw [← abs_of_pos (by positivity : 0 < μ p j+d),← abs_mul,hi,P_apply]
      split
      · rw [lp.coeFn_add,Pi.add_apply]; exact abs_add_le _ _
      rw [abs_zero]; positivity
    apply le_of_mul_le_mul_left _ (show 0 < μ p j+d by positivity)
    have h₀ := mul_le_mul_of_nonneg_right (inverse_weight hd hs j) (abs_nonneg (z j))
    linarith only [h₀,mul_le_mul_of_nonneg_left hc hd.le,mul_nonneg hv (abs_nonneg (y j))]
  refine le_trans ?_ (hl.trans ((norm_add_le _ _).trans ?_))
  · rw [norm_smul,Real.norm_of_nonneg hd.le]
  · rw [norm_absX,norm_smul,norm_absX,Real.norm_of_nonneg (by positivity : 0 ≤ 1+d)]

def rootGain (p : Data) (K : ℝ) := (1+2*rootGap p)*K/rootGap p

theorem RootPatch.inverse (h : RootPatch p r) (he : Elliptic p n x y)
    (he' : Elliptic p n x' y') (hp : pt x y ∈ ball (rootState p) r)
    (hp' : pt x' y ∈ ball (rootState p) r) (hs : s ∈ Icc (p.h-2) p.h)
    (hb : ‖lower p s (rootLoad p (pt x' y) - rootLoad p (pt x' y'))‖ ≤
      K*‖lower p s (y-y')‖) :
    ‖x-x'‖ ≤ rootGain p K*‖lower p s (y-y')‖ := by
  have hh := h.bound _ hp _ hp' _ ⟨show -p.h ≤ p.h by linarith [h.order],le_rfl⟩
  rw [pt_fst,pt_fst,pt_snd,pt_snd,lower_self,lower_self,lower_self,
    sub_self,norm_zero,mul_zero,add_zero] at hh
  have hd := h.gap
  have hg := inverse_split (x := x-x') (y := rootLoad p (pt x y)-rootLoad p (pt x' y))
    (z := rootLoad p (pt x' y)-rootLoad p (pt x' y')) (n := n)
    (by positivity : 0 < 2*rootGap p) hs (fun j => by
      have hi := he.shifted_diff he' (.refl n) j
      rw [show P n x' = x' from he'.2.1.1] at hi
      rw [sub_add_sub_cancel,show μ p j+2*rootGap p = μ p j-pb p by unfold rootGap; ring]
      exact hi)
  apply le_of_mul_le_mul_right _ hd
  rw [rootGain,mul_right_comm,div_mul_cancel₀ _ hd.ne']
  linarith only [hh,hg,mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+2*rootGap p by positivity)]


end FoldManifolds
