module
public import Solution.SlowSquare.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Superposition for the auxiliary slow variational equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

theorem SlowBox.make_linear (h : SlowBox p e a) (hl : l ≤ u)
    (hc : ContinuousOn G (Icc l u)) (hg : ∀ t ∈ Icc l u, ‖G t‖ ≤ 2*slowWidth p) (n : ℕ) (w : X) :
    ∃ y, SlowLinear p n e a l u G y ∧ y l = w := by
  let r := fun (t : ℝ) (v : E) => pt 0 (slowProduct p n a (G t) v.snd)
  have hr : ContinuousOn (Function.uncurry r) (Icc l u ×ˢ univ) := by
    have hx : ContinuousOn (fun z : ℝ × E => G z.1) (Icc l u ×ˢ univ) :=
      hc.comp continuousOn_fst fun _ hz => hz.1
    have hy : Continuous (fun z : ℝ × E => z.2.snd) := slowCL.continuous.comp continuous_snd
    exact pt_continuousOn continuousOn_const
      (((projectionCL n).continuous.comp_continuousOn (removeCL.continuous.comp_continuousOn
        (((productCL h.hh h.hL).continuous.comp_continuousOn hx).clm_apply
          hy.continuousOn))).const_smul a)
  have hk (t : ℝ) (ht : t ∈ Icc l u) (x y : E) :
      ‖r t x-r t y‖ ≤ feedbackLip p a * ‖x-y‖ := by
    dsimp only [r]
    rw [pt_sub,sub_self,pt_slow_norm,← slowProduct_sub_right h.hh h.hL]
    exact (slowProduct_norm h.hh h.hL h.ha _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hg t ht) (mul_nonneg h.ha (productScale_nonneg p)))
        (WithLp.norm_snd_le _ (x-y)) (norm_nonneg _) h.lip)
  obtain ⟨F,hF,hg'⟩ := exists_duhamel p e hl hr h.lip hk (pt 0 w)
  refine ⟨sPart (duhamel p e l (pt 0 w) F),⟨?_,hg⟩,by simp [sPart]⟩
  exact ((evolution_of_duhamel p h.he.1.le hl hF _).change_source
    (fun t ht => hg' t ht)).slow_heat

namespace SlowLinear

theorem zero (h : SlowBox p e a) (hl : l ≤ u)
    (hg : ∀ t ∈ Icc l u, ‖G t‖ ≤ 2*slowWidth p) (n : ℕ) :
    SlowLinear p n e a l u G 0 := by
  have hz : slowAction p n a G 0 = 0 := by
    funext t
    exact (norm_le_zero_iff.mp ((slowProduct_norm h.hh h.hL h.ha (n:=n) (G t) 0).trans
      (by rw [norm_zero,mul_zero])))
  refine ⟨?_,hg⟩
  rw [hz]
  exact ⟨hl,continuousOn_const,continuousOn_const,fun t _ j => by
    simp only [Pi.zero_apply,lp.coeFn_zero,mul_zero,zero_add]
    exact hasDerivAt_const _ _⟩

theorem add (h : SlowBox p e a) (hx : SlowLinear p n e a l u G x)
    (hy : SlowLinear p n e a l u G y) : SlowLinear p n e a l u G (x+y) := by
  have ha : slowAction p n a G (x+y) = slowAction p n a G x + slowAction p n a G y := by
    funext t
    simp only [slowAction,Pi.add_apply,slowProduct_comm (G t),slowProduct_add h.hh h.hL]
  refine ⟨?_,hx.bound⟩
  rw [ha]
  refine ⟨hx.ode.order,hx.ode.cont.add hy.ode.cont,hx.ode.load.add hy.ode.load,fun t ht j => ?_⟩
  simp only [Pi.add_apply,lp.coeFn_add]
  rw [mul_add,add_add_add_comm]
  exact (hx.ode.ode t ht j).add (hy.ode.ode t ht j)

theorem scale (h : SlowBox p e a) (hx : SlowLinear p n e a l u G x) (b : ℝ) :
    SlowLinear p n e a l u G (b • x) := by
  have ha : slowAction p n a G (b • x) = b • slowAction p n a G x := by
    funext t
    simp only [slowAction,Pi.smul_apply,slowProduct_scale h.hh h.hL]
  refine ⟨?_,hx.bound⟩
  rw [ha]
  refine ⟨hx.ode.order,hx.ode.cont.const_smul b,hx.ode.load.const_smul b,fun t ht j => ?_⟩
  simp only [Pi.smul_apply,lp.coeFn_smul,smul_eq_mul]
  rw [mul_left_comm,← mul_add]
  exact (hx.ode.ode t ht j).const_mul b

end SlowLinear

end FoldManifolds

