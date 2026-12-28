module
public import Solution.Orders.Heat
public import Solution.Diffusion.Weight
public import Solution.Mixed.KernelBound
public import Solution.Composition.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row selection and change of Sobolev order on a diffusion interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}

theorem directed_norm (ν : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) (x : X) :
    ‖directed ν S t x‖ ≤ ‖x‖ :=
  (diagonal_norm_le (directedFactor_le ν S t) x).trans_eq (one_mul _)

theorem directed_select (ν : ℕ → ℝ) (S : ℕ → Prop) (t : ℝ) (x : X) :
    directed ν S t (selectRows S x) = directed ν S t x := by
  apply eq_of_coords
  intro k
  by_cases hk : S k <;> simp [selectRows_apply,directed_apply,hk]

theorem directed_factor_eq (hd : 0 ≤ d*t) :
    Real.exp (-|d| * |t|) = Real.exp (-d*t) := by
  rw [neg_mul,← abs_mul,abs_of_nonneg hd,neg_mul]

namespace Diffusion
variable (h : Diffusion ν l u x f)
include h

theorem rows (S : ℕ → Prop) :
    Diffusion ν l u (selectRows S ∘ x) (selectRows S ∘ f) := by
  refine ⟨h.order,(selectRows S).continuous.comp_continuousOn h.cont,
    (selectRows S).continuous.comp_continuousOn h.load,fun t ht j => ?_⟩
  by_cases hj : S j
  · simp only [Function.comp_apply,selectRows_apply,ite_eq_left hj]
    exact h.ode t ht j
  simp only [Function.comp_apply,selectRows_apply,ite_eq_right hj,mul_zero,zero_add]
  exact hasDerivAt_const _ _

theorem between (hτ : τ ∈ Icc l u) (ht : t ∈ Icc l u) (j : ℕ) :
    x t j = response (ν j) τ (x τ j) (fun r => f r j) t := by
  have hc := (coeffCL j).continuous.comp_continuousOn h.load
  have hi : Heat (ν j) l u (fun r => x r j) (fun r => f r j) :=
    heat_of_ode ((coeffCL j).continuous.comp_continuousOn h.cont) hc (fun _ hs => h.ode _ hs j)
  exact hi.between hc hτ ht

end Diffusion

end FoldManifolds
