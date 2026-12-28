module
public import Solution.WeakFlux.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer from two terminal cancellations to the chart displacement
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

private theorem flux_arithmetic (ha : 0 ≤ a) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hd : 0 < d) (hT : 1/d ≤ T) (hk : a*T ≤ 1/4)
    (hL : B ≤ T) (ht : u-l ≤ T) :
    (u-l)*(a*(2*N+4*(a*(2*H+N)*(2*B))))+a*(4*(a*(H/d))+N)*(2*B)+a*(4*(a*B))*(H/d)
      ≤ a*T*(6*N+28*(a*H*B)) := by
  have h₀ := (mul_le_mul_of_nonneg_left hL ha).trans hk
  have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ a*(2*N+4*(a*(2*H+N)*(2*B))) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ T*a*N from mul_nonneg
    (mul_nonneg ((by positivity : 0 ≤ 1/d).trans hT) ha) hN)
  have h₃ := mul_le_mul_of_nonneg_right hL (show 0 ≤ a*N by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hT (show 0 ≤ a*a*H*B by positivity)
  rw [← mul_one_div H]
  linarith only [h₁,h₂,h₃,h₄]

namespace FluxTest
variable (h : FluxTest p n ν S l u a b d i C T N x y z G f₀ f₁ f₂ U)
include h

theorem transfer (hj : S j) :
    |(q p j)^((i-p.h)/2) * (z l j - delivered ν l u (fun s => slowProduct p n a (G s) (G s)) j)| ≤
    a*productScale p*C*T*(6*N+28*(a*productScale p*C*‖x l‖*(‖lower p i (x l)‖/d))) := by
  have hx := (h.raw.sub h.chart).sub h.linear
  have hi : -((x-z-y) l j) = z l j := by
    rw [Pi.sub_apply,Pi.sub_apply,h.start,sub_right_comm,sub_self,zero_sub,lp.coeFn_neg,
      Pi.neg_apply,neg_neg]
  rw [← hi,hx.low_return (h.trace j hj)]
  have hn : ν j ≤ b := by linarith only [h.mixed.1 j hj]
  have hd := delivered_difference h.order.2 h.raw.order hn hx.load
    (slowProduct_cont h.hh h.hL n a h.free.cont h.free.cont) h.residual_area
  refine hd.trans ?_
  simpa only [roll_start,h.start] using flux_arithmetic h.nonneg
    (div_nonneg (norm_nonneg _) h.hd.le) (norm_nonneg (x l)) h.allowance h.hd
      h.large h.small h.weak_size h.span

end FluxTest

end FoldManifolds

