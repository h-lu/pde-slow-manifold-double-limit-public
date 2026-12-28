module
public import Solution.Relaxation.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxing a time-dependent sequence of elliptic points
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

theorem shifted_solver (p : Data) (hu : 0 ≤ u) (d : ℝ) (x : X)
    (hf : ContinuousOn f (Icc 0 u)) :
    ∃ y : ℝ → X, Diffusion (fun j => μ p j+d) 0 u y f ∧ y 0 = x := by
  let F : Path := fun t => pt (fieldWeight (-d) 0 t • f (clampTime 0 u t)) 0
  have hF : Continuous F := by
    have hc := (fieldWeight_cont (-d) 0).smul
      (hf.comp_continuous (clamp_cont 0 u) (clamp_mem hu))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.comp
      (hc.prodMk continuous_const)
  have hy := (evolution_of_duhamel p (le_refl 0) hu hF (pt x 0)).fast_heat.weight d
  refine ⟨_,hy.load_eq (fun t ht => ?_),?_⟩
  · simp only [weightedField,F,pt_fst,clamp_eq ht,smul_smul,fieldWeight,← Real.exp_add]
    rw [show -d*(t-0)+ - -d*(t-0) = 0 by ring, Real.exp_zero,one_smul]
  · simp [weightedField,fieldWeight]

theorem relax_elliptic (hu : 0 ≤ u) (hd : 0 < d)
    (hf : ContinuousOn f (Icc 0 u)) (hg : ContinuousOn g (Icc 0 u))
    (he : ∀ t ∈ Icc 0 u, ∀ j, g t j = μ p j*f t j)
    (hm : SquareModulus u H f) (hH : 0 ≤ H) :
    ∃ y : ℝ → X, Diffusion (fun j => μ p j+d) 0 u y (fun t => g t + d • f t) ∧
      y 0 = f 0 ∧ ∀ t ∈ Icc 0 u, ‖y t-f t‖ ≤ Real.sqrt (relaxCost d)*H := by
  obtain ⟨y,hy,hi⟩ := shifted_solver p hu d (f 0)
    (hg.add ((continuousOn_const (c := d)).smul hf))
  refine ⟨y,hy,hi,fun _ ht => hy.relaxation (fun t hh j => ?_) hm hd
    (fun j => le_add_of_nonneg_left (μ_nonneg p j)) hi hH ht⟩
  change (g t + d • f t) j = _
  simp only [Pi.add_apply,Pi.smul_apply,lp.coeFn_add,lp.coeFn_smul,smul_eq_mul,he t hh,add_mul]


end FoldManifolds
