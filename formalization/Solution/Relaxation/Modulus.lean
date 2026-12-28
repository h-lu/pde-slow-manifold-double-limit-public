module
public import Solution.Point.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform time modulus for a moving equilibrium under linear relaxation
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

/-- The square of a time increment is bounded by a linear plus a quadratic term.
Only the linear term is needed at short times. -/
def SquareModulus (u H : ℝ) (f : ℝ → X) :=
  ∀ t ∈ Icc 0 u, ∀ s ∈ Icc 0 t, ‖f s-f t‖^2 ≤ H^2*((t-s)+(t-s)^2)

theorem exp_linear (_ht : 0 ≤ t) : t * Real.exp (-t) ≤ 1 := by
  rw [Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),one_mul]
  linarith [Real.add_one_le_exp t]

theorem decay_mul (hd : 0 < d) (hν : d ≤ a) (ht : 0 ≤ t) :
    Real.exp (-a*t) * (t+t^2) ≤ (1/d)*(1+2/d)*2 := by
  have hn := hd.trans_le hν
  have h₀ : Real.exp (-(a*t/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₁ : Real.exp (-(a*t/2))*t ≤ 2/d := by
    rw [le_div_iff₀ hd]
    have hi := exp_linear (show 0 ≤ a*t/2 by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_right hν (mul_nonneg
      (Real.exp_pos (-(a*t/2))).le ht)]
  rw [show -a*t = -(a*t/2)+ -(a*t/2) by ring,Real.exp_add]
  convert mul_le_mul h₁ (add_le_add h₀ h₁) (by positivity) (by positivity) using 1 <;> ring

theorem decay_slope (hd : 0 < d) (hν : d ≤ a) (ht : 0 < t) :
    Real.exp (-a*t/2)*a ≤ 4*(1+4/d)/(t+t^2) := by
  have hn := hd.trans_le hν
  have h₀ : Real.exp (-(a*t/4)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₁ : Real.exp (-(a*t/4))*t ≤ 4/d := by
    rw [le_div_iff₀ hd]
    have hi := exp_linear (show 0 ≤ a*t/4 by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_right hν (mul_nonneg
      (Real.exp_pos (-(a*t/4))).le ht.le)]
  have h₂ : a*t*Real.exp (-(a*t/4)) ≤ 4 := by
    linarith only [exp_linear (show 0 ≤ a*t/4 by positivity)]
  rw [le_div_iff₀ (by positivity : 0 < t+t^2),
    show -a*t/2 = -(a*t/4) + -(a*t/4) by ring,Real.exp_add]
  convert mul_le_mul h₂ (add_le_add h₀ h₁) (by positivity) (by norm_num) using 1
  ring

def relaxEnergy (ν : ℕ → ℝ) (t : ℝ) (f : ℝ → X) (x : X) (S : Finset ℕ) (s : ℝ) :=
  ∑ j ∈ S, Real.exp (-ν j*(t-s)/2) * (f s j-x j)^2

theorem relax_cont (hf : ContinuousOn f (Icc 0 t)) (ν : ℕ → ℝ) (x : X) (S : Finset ℕ) :
    ContinuousOn (relaxEnergy ν t f x S) (Icc 0 t) := by
  refine continuousOn_finsetSum _ (fun j _ => ContinuousOn.mul ?_
    ((((coeffCL j).continuous.comp_continuousOn hf).sub continuousOn_const).pow _))
  fun_prop

theorem relax_row (h : Diffusion ν 0 t f g) (hg : ∀ j, g s j = ν j*f₀ s j)
    (hs : s ∈ Ioo 0 t) (hd : 0 < d) (hν : ∀ j, d ≤ ν j) (j : ℕ) :
    ∃ v ≤ -(d/2)*(Real.exp (-ν j*(t-s)/2)*(f s j-f₀ t j)^2) +
      4*(1+4/d)/((t-s)+(t-s)^2)*(f₀ s j-f₀ t j)^2,
    HasDerivAt (fun r => Real.exp (-ν j*(t-r)/2)*(f r j-f₀ t j)^2) v s := by
  have hw : HasDerivAt (fun r => Real.exp (-ν j*(t-r)/2))
      (Real.exp (-ν j*(t-s)/2)*(ν j/2)) s := by
    convert ((((hasDerivAt_id' s).const_sub t).const_mul (-ν j)).div_const 2).exp using 1
    ring
  have hv := h.ode s hs j
  rw [hg] at hv
  have hx := hv.sub_const (f₀ t j)
  simp only [sq]
  refine ⟨_,?_,hw.fun_mul (hx.fun_mul hx)⟩
  have hl := decay_slope hd (hν j) (sub_pos.mpr hs.2)
  have he := (Real.exp_pos (-ν j*(t-s)/2)).le
  have h₀ := mul_le_mul_of_nonneg_right hl (sq_nonneg (f₀ s j-f₀ t j))
  have h₁ := mul_le_mul_of_nonneg_left (hν j) (mul_nonneg he (sq_nonneg (f s j-f₀ t j)))
  have h₂ := mul_nonneg (mul_nonneg he (hd.le.trans (hν j))) (sq_nonneg (f s j-f₀ s j))
  simp only [sq] at h₀
  linarith only [h₀,h₁,h₂]


end FoldManifolds
