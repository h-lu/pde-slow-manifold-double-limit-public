module
public import Solution.Relaxation.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite-energy estimate and passage to all modes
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
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

def relaxCost (d : ℝ) := 8*(1+4/d)/d

theorem relaxCost_pos (hd : 0 < d) : 0 < relaxCost d := by unfold relaxCost; positivity

theorem relax_initial (h : SquareModulus t H f₀) (ht : 0 ≤ t)
    (hd : 0 < d) (hν : ∀ j, d ≤ ν j) (he : f 0 = f₀ 0) (S : Finset ℕ) :
    relaxEnergy ν t f (f₀ t) S 0 ≤ relaxCost d * H^2 := by
  have ha := h _ (right_mem_Icc.mpr ht) _ (left_mem_Icc.mpr ht)
  rw [sub_zero] at ha
  have hg : relaxEnergy ν t f (f₀ t) S 0 ≤
      Real.exp (-(d/2)*t)*∑ j ∈ S, ((f₀ 0-f₀ t) j)^2 := by
    rw [Finset.mul_sum,relaxEnergy,he]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lp.coeFn_sub,Pi.sub_apply,sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right (hν j) ht])) (sq_nonneg _)
  refine (hg.trans (mul_le_mul_of_nonneg_left ((sum_sq_le _ _).trans ha)
    (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ((decay_mul (half_pos hd) le_rfl ht).trans ?_) (sq_nonneg _)
  unfold relaxCost
  rw [show (1/(d/2))*(1+2/(d/2))*2 = 4*(1+4/d)/d by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) hd.le

theorem relax_sum (h : Diffusion ν 0 t f g)
    (hg : ∀ s ∈ Icc 0 t, ∀ j, g s j = ν j*f₀ s j)
    (hm : SquareModulus t H f₀) (hd : 0 < d) (hν : ∀ j, d ≤ ν j)
    (he : f 0 = f₀ 0) (S : Finset ℕ) :
    ∑ j ∈ S, ((f t-f₀ t) j)^2 ≤ relaxCost d*H^2 := by
  set E := relaxEnergy ν t f (f₀ t) S
  have ht := right_mem_Icc.mpr h.order
  have hh := gronwall_of_deriv (k := -(d/2))
    ((relax_cont h.cont ν (f₀ t) S).sub (continuousOn_const (c := relaxCost d*H^2)))
    (fun s hs => by
      choose v hv dv using relax_row h (hg _ (Ioo_subset_Icc_self hs)) hs hd hν
      refine ⟨_,?_,(HasDerivAt.fun_sum
        (A := fun j r => Real.exp (-ν j*(t-r)/2)*(f r j-f₀ t j)^2)
        (u := S) (fun j _ => dv j)).sub_const _⟩
      have hl := Finset.sum_le_sum (s := S) (fun j _ => hv j)
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hl
      refine hl.trans ?_
      rw [Pi.sub_apply,mul_sub,neg_mul (d/2) (relaxCost d*H^2),sub_neg_eq_add]
      apply add_le_add_right
      have hpos := sub_pos.mpr hs.2
      have h₀ := (sum_sq_le (f₀ s-f₀ t) S).trans (hm _ ht _ (Ioo_subset_Icc_self hs))
      simp only [lp.coeFn_sub,Pi.sub_apply] at h₀
      refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_eq ?_
      rw [mul_comm (H^2),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      unfold relaxCost
      field_simp
      ring) ht
  have hi := relax_initial hm h.order hd hν he S
  have hf := hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hi))
  simpa [relaxEnergy,lp.coeFn_sub] using sub_nonpos.mp hf

theorem Diffusion.relaxation (h : Diffusion ν 0 u f g)
    (hg : ∀ s ∈ Icc 0 u, ∀ j, g s j = ν j*f₀ s j)
    (hm : SquareModulus u H f₀) (hd : 0 < d) (hν : ∀ j, d ≤ ν j)
    (he : f 0 = f₀ 0) (hH : 0 ≤ H) (ht : t ∈ Icc 0 u) :
    ‖f t-f₀ t‖ ≤ Real.sqrt (relaxCost d) * H := by
  have hu := Icc_subset_Icc_right (b := 0) ht.2
  have hh := le_of_tendsto (hasSum_sq (f t-f₀ t)) (Eventually.of_forall
    (relax_sum (h.restrict le_rfl ht.1 ht.2) (fun s hs => hg _ (hu hs))
      (fun y hy => hm y (hu hy)) hd hν he))
  rw [← Real.sqrt_sq hH,← Real.sqrt_mul (relaxCost_pos hd).le]
  exact Real.le_sqrt_of_sq_le hh


end FoldManifolds
