module
public import Solution.LinearFlow.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint continuity of individual columns of the starting path
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

variable {V V' : Path} {a R : ℝ}

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
include h he he'

theorem column_change (hy : Extended p n e (past p e) (last p e) Y)
    (hz : Extended p n e (past p e) (last p e) Z) (hv : VarPath p n e Y a V)
    (hv' : VarPath p n e Z a V') (hR : ∀ r ∈ stepInterval p e, ‖V' r‖ ≤ R)
    (ht : t ∈ stepInterval p e) :
    ‖V t-V' t‖ ≤ flowCost p l b C e * (‖V (past p e)-V' (past p e)‖ + stepLength p e *
      (2*jacLip p l b C M * (flowCost p l b C e * ‖Y (past p e)-Z (past p e)‖) * (|a|+R))) := by
  have hd := h.jacLip_nn
  have hr := (norm_nonneg _).trans (hR t ht)
  have hf := flowCost_pos p l b C e
  let D := 2*jacLip p l b C M * (flowCost p l b C e * ‖Y (past p e)-Z (past p e)‖) * (|a|+R)
  have hD : 0 ≤ D := by unfold D; positivity
  refine h.residual he (Y := Y) (n := n) (V := V-V')
    (Evolution.difference hv hv') hD (fun r hs => ?_) ht
  simp only [Pi.sub_apply]
  rw [sub_right_comm,← map_sub,Prod.mk_sub_mk,sub_zero,sub_sub_cancel]
  exact (h.change_norm he he' hs n (Y r) (Z r) (V' r) a).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.depend he hy hz hs) (by positivity))
      (add_le_add_right (hR _ hs) _) (by positivity) (by positivity))

theorem column_continuous {S : Set W} {Y V : W → Path}
    (hy : ∀ w ∈ S, Extended p n e (past p e) (last p e) (Y w))
    (hv : ∀ w ∈ S, VarPath p n e (Y w) a (V w))
    (hy₀ : ContinuousOn (fun w => Y w (past p e)) S)
    (hv₀ : ContinuousOn (fun w => V w (past p e)) S) :
    ContinuousOn (fun z : ℝ × W => V z.2 z.1) (stepInterval p e ×ˢ S) := by
  rintro ⟨t,w⟩ ⟨ht,hw⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv _ hw).cont
  let D := fun v => flowCost p l b C e * (‖V v (past p e)-V w (past p e)‖ + stepLength p e *
    (2*jacLip p l b C M * (flowCost p l b C e * ‖Y v (past p e)-Y w (past p e)‖) * (|a|+R)))
  have hc : ContinuousOn D S := continuousOn_const.mul ((hv₀.sub continuousOn_const).norm.add
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.mul
      (hy₀.sub continuousOn_const).norm)).mul continuousOn_const)))
  have hu : ContinuousOn (fun z : ℝ × W => D z.2 + ‖V w z.1-V w t‖) (stepInterval p e ×ˢ S) :=
    (hc.comp (continuousOn_snd (s := stepInterval p e ×ˢ S)) (fun _ hz => hz.2)).add
      ((((hv _ hw).cont.comp (continuousOn_fst (s := stepInterval p e ×ˢ S)) (fun _ hz => hz.1)).sub continuousOn_const).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd := hu (t,w) ⟨ht,hw⟩
  change Tendsto _ _ (𝓝 (D w + ‖V w t-V w t‖)) at hd
  rw [show D w = 0 by simp [D],sub_self,norm_zero,add_zero] at hd
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V w z.1) _).trans
    (add_le_add_left (h.column_change he he' (hy _ hz.2) (hy _ hw) (hv _ hz.2)
      (hv _ hw) hR hz.1) _)

end ForceJets


end FoldManifolds
