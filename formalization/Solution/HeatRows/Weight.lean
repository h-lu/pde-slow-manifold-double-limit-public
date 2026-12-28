module
public import Solution.HeatRows.Weak
public import Solution.Mixed.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The heat of a high frequency input in a shifted norm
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

def freeHeat (ν : ℕ → ℝ) (l : ℝ) (v : X) (t : ℝ) := fieldHeat ν (t-l) v

theorem freeHeat_start (ν : ℕ → ℝ) (l : ℝ) (v : X) : freeHeat ν l v l = v := by
  apply eq_of_coords
  intro k
  simp only [freeHeat,fieldHeat,diagonal_apply (damping_le _ _),damping,sub_self,
    max_self,mul_zero,Real.exp_zero,one_mul]

theorem freeHeat_flow (hν : ∀ k, 0 ≤ ν k) (hu : l ≤ u) (v : X) :
    Diffusion ν l u (freeHeat ν l v) 0 := by
  refine ⟨hu,((fieldHeat_continuous ν).comp
    (f := fun r => (r-l,v)) ((continuous_id'.sub continuous_const).prodMk
    continuous_const)).continuousOn,continuousOn_const,fun t ht j => ?_⟩
  have hc : HasDerivAt (fun r => Real.exp (-ν j*(r-l))*v j)
      (-ν j * freeHeat ν l v t j + (0 : ℝ → X) t j) t := by
    rw [freeHeat,fieldHeat_apply hν (sub_nonneg.mpr ht.1.le)]
    convert ((((hasDerivAt_id' t).sub_const l).const_mul (-ν j)).exp).mul_const (v j) using 1
    change _ + (0:ℝ) = _
    ring
  apply hc.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht.1] with r hr
  exact fieldHeat_apply hν (sub_nonneg.mpr hr.le) _ j

theorem Diffusion.tail_decay (h : Diffusion ν l u x 0)
    (hv : ∀ k, d ≤ ν k ∨ x l k = 0) (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ ‖x l‖*Real.exp (-d*(t-l)) := by
  rw [mul_comm]
  apply norm_le_of_coords_mul (Real.exp_pos _).le
  intro j
  rw [h.between (left_mem_Icc.mpr h.order) ht j,response]
  simp only [Pi.zero_apply,lp.coeFn_zero,mul_zero,intervalIntegral.integral_zero,add_zero]
  rcases hv j with hν|hx
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hν) (sub_nonneg.mpr ht.1))) (abs_nonneg _)
  simp [hx]

theorem Diffusion.tail_area (h : Diffusion ν l u x 0) (hd : 0 < d)
    (hv : ∀ k, d ≤ ν k ∨ x l k = 0) :
    Area l u (‖x l‖/d) (fun t => ‖x t‖) := by
  rw [← mul_one_div]
  exact ((Area.exponential hd l u).mul (norm_nonneg _)).majorize h.order h.cont.norm
    fun t ht => ⟨norm_nonneg _,h.tail_decay hv ht⟩

end FoldManifolds
