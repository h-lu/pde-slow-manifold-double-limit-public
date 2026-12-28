module
public import Solution.Differentiation.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint continuity in operator norm of the Fréchet derivatives of finite prefixes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

theorem ForceJets.joint_column (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1) {a : ℝ} {S : Set D} {Y V : D → Path}
    (hy : ∀ w ∈ S, Extended p n e (past p e) (last p e) (Y w))
    (hv : ∀ w ∈ S, VarPath p n e (Y w) a (V w))
    (hy₀ : ContinuousOn (fun w => Y w (past p e)) S)
    (hv₀ : ContinuousOn (fun w => V w (past p e)) S) :
    ContinuousOn (fun z : ℝ × FoldManifolds.D => V z.2 z.1) (stepInterval p e ×ˢ S) := by
  rintro ⟨t,w⟩ ⟨ht,hw⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv _ hw).cont
  let D := fun v => flowCost p l b C e * (‖V v (past p e)-V w (past p e)‖ + stepLength p e *
    (2*jacLip p l b C M * (flowCost p l b C e * ‖Y v (past p e)-Y w (past p e)‖) * (|a|+R)))
  have hc : ContinuousOn D S := continuousOn_const.mul ((hv₀.sub continuousOn_const).norm.add
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.mul
      (hy₀.sub continuousOn_const).norm)).mul continuousOn_const)))
  have hu : ContinuousOn (fun z : ℝ × FoldManifolds.D => D z.2 + ‖V w z.1-V w t‖) (stepInterval p e ×ˢ S) :=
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


theorem continuousOn_active {α : Type} [TopologicalSpace α] {A : α → D →L[ℝ] E} {T : Set α}
    (hn : 0 < n) (h : ∀ z ∈ T, ∀ w, A z (activeCL n w) = A z w)
    (hc : ∀ w, ContinuousOn (fun z => A z w) T) : ContinuousOn A T := by
  let f := fun j => coeffCL j ∘L extLI.toContinuousLinearMap ∘L labelCL
  have hi (j : ℕ) : ContinuousOn (fun z => (f j).smulRight (A z (par 0 (tail (axis j))))) T :=
    (ContinuousLinearMap.smulRightL ℝ D E (f j)).continuous.comp_continuousOn (hc _)
  have ht : ContinuousOn (fun z => timeCL.smulRight (A z (par 1 0))) T :=
    (ContinuousLinearMap.smulRightL ℝ D E timeCL).continuous.comp_continuousOn (hc _)
  refine (ht.add (continuousOn_finsetSum (Finset.range n) (fun j _ => hi j))).congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  rw [← h z hz v,activeCL,add_apply,map_add,Pi.add_apply,add_apply,sum_apply]
  congr 1
  · change A z (par v.fst 0) = v.fst • A z (par 1 0)
    rw [← map_smul]
    apply congrArg
    exact par_ext (by simp) (by simp)
  · change A z (parLabel (tailCL (P n (ext v.snd)))) = _
    rw [P_sum hn,map_sum,map_sum,map_sum]
    simp only [map_smul,ContinuousLinearMap.smulRight_apply]
    rfl

variable {B : D → Path} {U : Set D}

theorem PathFamily.column_cont (hf : PathFamily p n e U B) (h : ForceJets p l K b C M)
    (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) (u : D) :
    ContinuousOn (fun z : ℝ × D => pathColumn B z.2 z.1 u) (stepInterval p e ×ˢ U) := by
  have hl := left_mem_Icc.mpr (h.interval he).le
  refine h.joint_column he he' hf.evolves (V := fun x t => pathColumn B x t u)
    (fun _ hx => hf.variation h he he' hx u) ?_ ?_
  · exact fun _ hx => (hf.fixed hx hl).continuousAt.continuousWithinAt
  · exact fun _ hx => (((hf.fixed hx hl).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt

theorem WideSteps.operators (hf : WideSteps p n e f) (h : ForceJets p l K b C M)
    (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1)
    (hb : PathFamily p n e (wideSet p e) (readPrefix p n e f j)) :
    ContinuousOn (fun z : ℝ × D => pathColumn (readPrefix p n e f j) z.2 z.1)
      (stepInterval p e ×ˢ wideSet p e) := by
  have hm : J p e ≤ max (J p e) j := le_max_left _ _
  exact continuousOn_active ((J_pos p e).trans_le hm)
    (fun _ hz => hf.active_derivative hb hz.2 hz.1 hm (le_max_right _ _))
    (hb.column_cont h he he')

end FoldManifolds
