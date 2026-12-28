module
public import Solution.Cut.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exchanging a high input and a weak direction by rectangular differences
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

theorem exchange_directions {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} {D : V → V →L[ℝ] ℝ} {x y z : V} (hd : ∀ v, HasFDerivAt h (D v) v)
    (hb : ∀ v, ∀ s : ℝ, 0 < s → |D (v+s • z) (x-y) - D v (x-y)| ≤ s*M) :
    |D x z - D y z| ≤ M := by
  have H (u v : V) (s : ℝ) : HasDerivAt (fun r : ℝ => h (u+r • v)) (D (u+s • v) v) s :=
    (hd _).comp_hasDerivAt s (f := fun r : ℝ => u+r • v)
      (by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add u)
  have hl := ((H x z 0).sub (H y z 0)).tendsto_slope_zero_right.abs
  simp only [zero_smul,add_zero,zero_add,Pi.sub_apply] at hl
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  have hi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a : ℝ => h (y+t • z+a • (x-y)) - h (y+a • (x-y)))
    (f' := fun a => D (y+t • z+a • (x-y)) (x-y) - D (y+a • (x-y)) (x-y))
    (fun a _ => ((H (y+t • z) (x-y) a).sub (H y (x-y) a)).hasDerivWithinAt)
    (C := t*M) (fun a _ => by rw [Real.norm_eq_abs,add_right_comm]; exact hb _ _ ht₀)
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul,zero_smul,add_zero,add_right_comm y (t • z),add_sub_cancel,
    Real.norm_eq_abs,sub_zero,abs_one,mul_one] at hi
  rw [smul_eq_mul,abs_mul,abs_inv,abs_of_pos ht₀,inv_mul_le_iff₀ ht₀,sub_sub_sub_comm]
  exact hi

namespace ForceJets
variable (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C F)
  (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e) (he' : e ≤ 1)
include h hf he ht he'

theorem distant_field (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j)
    (hv : HighPair j (x-y)) (w : E) :
    |lower p i (jac p F e t x (0,w) - jac p F e t y (0,w)) k| ≤
      remoteScale p k * jacRemote p l b C M * ‖obs p i w‖ * ‖x-y‖ := by
  let B := coeffCL k ∘L lowerCL hi.2
  let D := fun a : E => B ∘L (jac p F e t a) ∘L (ContinuousLinearMap.inr ℝ ℝ E)
  let f := fun a : E => B (srcMap p F e (t,a))
  have hd (v) : HasFDerivAt f (D v) v := by
    have hg : HasFDerivAt (fun y : E => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) v :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact B.hasFDerivAt.comp v (((h.src_smooth hf he ht v).differentiableAt
      one_ne_zero).hasFDerivAt.comp v hg)
  rw [lower_sub p hi.2,lp.coeFn_sub,Pi.sub_apply]
  apply exchange_directions (x := x) (y := y) (z := w) hd
  intro a s hs
  have hi' := h.jac_remote hf he ht he' (a₁ := i) (a₂ := p.h)
    ⟨hi,Or.inl ⟨rfl,rfl⟩⟩ hk (a+s • w) a (0,x-y) rfl hv
  rw [lower_sub p hi.2,lp.coeFn_sub,Pi.sub_apply,add_sub_cancel_left,obs_smul hi.2,
    norm_smul,Real.norm_eq_abs,abs_of_pos hs] at hi'
  simp only [orderSize,abs_zero,obs_self,zero_add] at hi'
  exact hi'.trans_eq (by ring)

end ForceJets

end FoldManifolds
