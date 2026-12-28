module
public import Solution.WeakFlux.Difference
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of replacing the feedback by the square of the free heat path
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
variable {a₀ b₀ c₀ U₀ V₀ H₀ C₀ : ℝ} {X₀ X₁ Z W₀ W₁ Y Y₀ : ℝ → X}
variable {f₀ f₁ f₂ : ℝ → X}

namespace FluxTest
variable (h : FluxTest p n ν S l u a b d i C T N x y z G f₀ f₁ f₂ U)
include h

omit h in
private theorem rearrange' (v w x y z : X) :
    v + (w+x) - y = v + (w-z+x) + (z-y) := by abel

theorem residual_diff (ht : t ∈ Icc l u) :
    (f₀-f₂-f₁-(fun s => slowProduct p n a (G s) (G s))) t =
      slowProduct p n a (U t) ((x-z-y) t) +
        slowProduct p n a ((x t-G t)+z t) (y t) + slowProduct p n a (G t) ((y-G) t) := by
  rw [Pi.sub_apply,h.residual _ ht,show (y-G) t = y t-G t from rfl,slowProduct_add h.hh h.hL,
    slowProduct_add h.hh h.hL,slowProduct_sub h.hh h.hL,slowProduct_sub_right h.hh h.hL]
  exact rearrange' _ _ _ _ _

theorem residual_bound (ht : t ∈ Icc l u) :
    ‖roll p i b l (f₀-f₂-f₁-(fun s => slowProduct p n a (G s) (G s))) t‖ ≤
      a*productScale p*C*(2*N + 4*(a*productScale p*C*(2*‖x l‖+N)*(2*(‖roll p i b l y l‖/d)))) +
      a*productScale p*C*(4*(a*productScale p*C*(‖x l‖/d))+N)*‖roll p i b l y t‖ +
      a*productScale p*C*(4*(a*productScale p*C*(‖roll p i b l y l‖/d)))*‖G t‖ := by
  rw [roll,Function.comp_apply,weightedField,h.residual_diff ht,smul_add,smul_add,
    lower_add p h.order.2,lower_add p h.order.2]
  have hx := (norm_add_le (x t-G t) (z t)).trans
    (add_le_add (h.strong_packet.error _ ht) (h.chart_bound t ht))
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((h.left ht).trans (mul_le_mul_of_nonneg_left (h.remainder ht) h.nonneg))
    ((h.product _ _ y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx h.nonneg) (norm_nonneg _))))) ?_)
  refine (h.product t (G t) (y-G)).trans ?_
  rw [roll_sub h.order.2,mul_right_comm _ ‖G t‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.weak_packet.error _ ht) h.nonneg) (norm_nonneg _)

theorem residual_area : Area l u
    ((u-l)*(a*productScale p*C*(2*N + 4*(a*productScale p*C*(2*‖x l‖+N)*(2*(‖roll p i b l y l‖/d))))) +
      a*productScale p*C*(4*(a*productScale p*C*(‖x l‖/d))+N)*(2*(‖roll p i b l y l‖/d)) +
      a*productScale p*C*(4*(a*productScale p*C*(‖roll p i b l y l‖/d)))*(‖x l‖/d))
    (fun t => ‖roll p i b l (f₀-f₂-f₁-(fun s => slowProduct p n a (G s) (G s))) t‖) := by
  have hd := h.hd
  have hN := h.allowance
  have ha := h.nonneg
  have h₀ : 0 ≤ a*productScale p*C*(2*N + 4*(a*productScale p*C*(2*‖x l‖+N)*(2*(‖roll p i b l y l‖/d)))) := by
    generalize a*productScale p*C = A at *
    positivity
  have h₁ : 0 ≤ a*productScale p*C*(4*(a*productScale p*C*(‖x l‖/d))+N) := by
    generalize a*productScale p*C = A at *
    positivity
  have h₂ : 0 ≤ a*productScale p*C*(4*(a*productScale p*C*(‖roll p i b l y l‖/d))) := by
    generalize a*productScale p*C = A at *
    positivity
  refine (((Area.constant h₀ l u).add (h.weak_packet.total.mul h₁) h.raw.order).add
    (h.strong_packet.cost.mul h₂) h.raw.order).majorize h.raw.order ?_
      (fun t ht => ⟨norm_nonneg _,h.residual_bound ht⟩)
  have hc := ((h.raw.load.sub h.chart.load).sub h.linear.load).sub
    (slowProduct_cont h.hh h.hL n a h.free.cont h.free.cont)
  exact ((lowerCL h.order.2).continuous.comp_continuousOn
    ((fieldWeight_cont (-b) l).continuousOn.smul hc)).norm

end FluxTest

end FoldManifolds
