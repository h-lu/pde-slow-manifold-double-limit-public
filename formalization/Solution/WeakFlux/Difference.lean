module
public import Solution.WeakFlux.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equation and mixed traces after removing the linear response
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

theorem trace (j : ℕ) (hj : S j) : (x-z-y) u j = 0 := by
  rw [Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,h.terminal j hj,h.end_linear j hj,sub_zero]

theorem edge : edgeNorm S l u (roll p i b l (x-z-y)) ≤ N := by
  have hd : selectRows S (roll p i b l (x-z-y) u) = 0 := by
    apply eq_of_coords
    intro j
    by_cases hj : S j
    · simp only [roll_coord h.order.2,selectRows_apply,ite_eq_left hj,h.trace j hj,
        mul_zero,lp.coeFn_zero,Pi.zero_apply]
    simp [selectRows_apply,hj]
  rw [edgeNorm,hd,norm_zero,zero_add,roll_start,Pi.sub_apply,Pi.sub_apply,h.start,
    sub_right_comm,sub_self,zero_sub]
  refine (selectRows_norm _ _).trans ((norm_lower_le p h.order.2 _).trans ?_)
  rw [norm_neg]
  exact h.chart_bound _ (left_mem_Icc.mpr h.raw.order)

theorem product (t : ℝ) (w : X) (V : ℝ → X) :
    ‖lower p i (fieldWeight (-b) l t • slowProduct p n a w (V t))‖ ≤
      a*productScale p*C*‖w‖*‖roll p i b l V t‖ :=
  (rolled_product h.hh h.hL h.ha h.order b l V w t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.price (norm_nonneg _))
      (norm_nonneg _))

theorem left (ht : t ∈ Icc l u) :
    ‖lower p i (fieldWeight (-b) l t • slowProduct p n a (U t) ((x-z-y) t))‖ ≤
      a*productScale p*C*‖roll p i b l (x-z-y) t‖ :=
  (rolled_product h.hh h.hL h.ha h.order b l (x-z-y) (U t) t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.coeff _ ht)
      (mul_nonneg h.ha (productScale_nonneg _))) (norm_nonneg _))

theorem load (ht : t ∈ Icc l u) :
    ‖roll p i b l (f₀-f₂-f₁) t‖ ≤
      a*productScale p*C*‖roll p i b l (x-z-y) t‖ +
      a*productScale p*C*(2*‖x l‖+N)*‖roll p i b l y t‖ := by
  rw [roll,Function.comp_apply,weightedField,h.residual t ht,smul_add,lower_add p h.order.2]
  have hx := (norm_add_le (x t) (z t)).trans (add_le_add (h.peak ht) (h.chart_bound t ht))
  exact (norm_add_le _ _).trans (add_le_add (h.left ht)
    ((h.product _ (x t+z t) y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx h.nonneg) (norm_nonneg _))))

theorem remainder (ht : t ∈ Icc l u) : ‖roll p i b l (x-z-y) t‖ ≤
    2*N + 4*(a*productScale p*C*(2*‖x l‖+N)*(2*(‖roll p i b l y l‖/d))) := by
  have hp := mul_nonneg h.nonneg (add_nonneg
    (show 0 ≤ 2*‖x l‖ by positivity) h.allowance)
  have hd := ((h.raw.sub h.chart).sub h.linear).roll h.order.2 b
  exact (hd.absorb_rows h.mixed h.nonneg h.absorb (h.weak_packet.total.mul hp)
    (fun _ hr => h.load hr) t ht).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left h.edge (by norm_num : (0:ℝ) ≤ 2)) _)

end FluxTest

end FoldManifolds
