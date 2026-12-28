module
public import Solution.Launch.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dependence on translated initial data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {a' : ℝ}

theorem Pulse.difference (hv : Pulse p n e τ Y a V) (hv' : Pulse p n e τ Y a' V') :
    Pulse p n e τ Y (a-a') (V-V') :=
  (Evolution.difference hv hv').change_source fun _ _ => (map_sub _ _ _).symm

theorem Pulse.scalar (hv : Pulse p n e τ Y a V) (r : ℝ) :
    Pulse p n e τ Y (r*a) (r • V) := by
  refine Evolution.change_source (F := r • (fun t => rhsJac p n e t (Y t) (a,V t)))
    ⟨hv.1,continuousOn_const.smul hv.2.1,continuousOn_const.smul hv.2.2.1,
      fun _ _ => ⟨P_pde _,P_pde _⟩,?_⟩ (fun _ _ => (map_smul _ r _).symm)
  intro j
  simp only [Pi.smul_apply,WithLp.smul_fst,WithLp.smul_snd,lp.coeFn_smul,smul_eq_mul]
  exact ⟨(hv.2.2.2.2 j).1.scale r,(hv.2.2.2.2 j).2.scale r⟩

theorem Pulse.add (hv : Pulse p n e τ Y a V) (hv' : Pulse p n e τ Y a' V') :
    Pulse p n e τ Y (a+a') (V+V') := by
  simpa only [neg_smul,one_smul,neg_one_mul,sub_neg_eq_add] using hv.difference (hv'.scalar (-1))

namespace LaunchTime
variable (d : LaunchTime p e τ) (h : ForceJets p l K b C M)
include d h

theorem unique (hv : Pulse p n e τ Y a V) (hv' : Pulse p n e τ Y a V')
    (hi : V τ = V' τ) : EqOn V V' (launchSpan p e τ) := by
  intro t ht
  have hd := hv.difference hv'
  rw [sub_self] at hd
  have heq := d.uniform h hd ht
  rw [Pi.sub_apply,Pi.sub_apply,hi,sub_self,norm_zero,mul_zero] at heq
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm heq (norm_nonneg _)))

theorem remainder (hy : Extended p n e τ (last p e) Y)
    (hz : Extended p n e τ (last p e) Z) (hv : Pulse p n e τ Y 0 V)
    (ht : t ∈ launchSpan p e τ) :
    ‖Z t-Y t-V t‖ ≤ flowCost p l b C e *
      (‖Z τ-Y τ-V τ‖ + stepLength p e *
        (2*jacLip p l b C M*(flowCost p l b C e*‖Z τ-Y τ‖)^2)) := by
  have := h.jacLip_nn
  let R := 2*jacLip p l b C M * (flowCost p l b C e*‖Z τ-Y τ‖)^2
  have hR : 0 ≤ R := by unfold R; positivity
  have hd := (hz.evolution.full.difference hy.evolution.full).difference
    (F := (fun t => cutForce p n e t (Z t)) - (fun t => cutForce p n e t (Y t)))
    (H := fun t => rhsJac p n e t (Y t) (0,V t)) (Z := V) hv
  refine d.residual h (Y := Y) (n := n) (V := Z-Y-V) hd hR (fun r hr => ?_) ht
  simp only [Pi.sub_apply]
  rw [sub_sub,← map_add,Prod.mk_add_mk,zero_add,add_sub_cancel]
  exact (h.taylor d.small d.one (d.range hr) n (Y r) (Z r)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (d.depend h hz hy hr) _) (by positivity))

theorem linear_map (hy : ContinuousOn Y (launchSpan p e τ)) (ht : t ∈ launchSpan p e τ) (n : ℕ) :
    ∃ T : E →L[ℝ] E, ∀ V, Pulse p n e τ Y 0 V → T (V τ) = V t := by
  choose U hu hu₀ using d.pulse h hy n 0
  let a : E →ₗ[ℝ] E :=
    { toFun := fun x => U x t
      map_add' := by
        intro x y
        have ha := (hu x).add (hu y)
        rw [zero_add] at ha
        exact d.unique h (hu (x+y)) ha (by rw [hu₀,Pi.add_apply,hu₀,hu₀]) ht
      map_smul' := by
        intro c x
        have hs := (hu x).scalar c
        rw [mul_zero] at hs
        exact d.unique h (hu (c • x)) hs (by rw [hu₀,Pi.smul_apply,hu₀]) ht }
  have ha (x : E) : ‖a x‖ ≤ flowCost p l b C e * ‖x‖ := by
    simpa only [hu₀] using! d.uniform h (hu x) ht
  exact ⟨a.mkContinuous _ ha,fun V hv => d.unique h (hu _) hv (hu₀ _) ht⟩

theorem differentiable {Z : W → Path} {T : W →L[ℝ] E}
    (hz : ∀ᶠ v in 𝓝 w, Extended p n e τ (last p e) (Z v))
    (hi : HasFDerivAt (fun v => Z v τ) T w) (ht : t ∈ launchSpan p e τ) :
    DifferentiableAt ℝ (fun v => Z v t) w ∧
      ∀ u V, Pulse p n e τ (Z w) 0 V → V τ = T u →
        fderiv ℝ (fun v => Z v t) w u = V t := by
  have hw := hz.self_of_nhds
  obtain ⟨U,hu⟩ := d.linear_map h hw.continuous ht n
  have H : HasFDerivAt (fun v => Z v t) (U ∘L T) w := by
    have hd := h.stepLength_pos d.small
    have hj := h.jacLip_nn
    refine derivative_from_initial (flowCost_pos p l b C e)
      (D := stepLength p e * (2*jacLip p l b C M)) (by positivity)
      (flowCost_pos p l b C e).le hi ?_
    filter_upwards [hz] with v hv
    obtain ⟨V,hV,hV₀⟩ := d.pulse h hw.continuous n 0 (T (v-w))
    have heq := d.remainder h hw hv hV ht
    rw [← hu V hV,hV₀,← mul_assoc (stepLength p e)] at heq
    exact heq
  refine ⟨H.differentiableAt,fun u V hV hi => ?_⟩
  rw [H.fderiv,ContinuousLinearMap.comp_apply,← hi,hu V hV]

theorem derivative_path {Z : W → Path} {T : W →L[ℝ] E}
    (hz : ∀ᶠ v in 𝓝 w, Extended p n e τ (last p e) (Z v))
    (hi : HasFDerivAt (fun v => Z v τ) T w) (u : W) :
    Pulse p n e τ (Z w) 0 (fun t => fderiv ℝ (fun v => Z v t) w u) := by
  obtain ⟨V,hV,hV₀⟩ := d.pulse h hz.self_of_nhds.continuous n 0 (T u)
  exact hV.congr fun _ ht => ((d.differentiable h hz hi ht).2 u V hV hV₀).symm

theorem column_change (hy : Extended p n e τ (last p e) Y)
    (hz : Extended p n e τ (last p e) Z) (hv : Pulse p n e τ Y a V)
    (hv' : Pulse p n e τ Z a V') (hR : ∀ r ∈ launchSpan p e τ, ‖V' r‖ ≤ R)
    (ht : t ∈ launchSpan p e τ) :
    ‖V t-V' t‖ ≤ flowCost p l b C e * (‖V τ-V' τ‖ + stepLength p e *
      (2*jacLip p l b C M * (flowCost p l b C e * ‖Y τ-Z τ‖) * (|a|+R))) := by
  have hd := h.jacLip_nn
  have hr := (norm_nonneg _).trans (hR t ht)
  have hf := flowCost_pos p l b C e
  let D := 2*jacLip p l b C M * (flowCost p l b C e * ‖Y τ-Z τ‖) * (|a|+R)
  have hD : 0 ≤ D := by unfold D; positivity
  refine d.residual h (Y := Y) (n := n) (V := V-V')
    (Evolution.difference hv hv') hD (fun r hs => ?_) ht
  simp only [Pi.sub_apply]
  rw [sub_right_comm,← map_sub,Prod.mk_sub_mk,sub_zero,sub_sub_cancel]
  exact (h.change_norm d.small d.one (d.range hs) n (Y r) (Z r) (V' r) a).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (d.depend h hy hz hs) (by positivity))
      (add_le_add_right (hR _ hs) _) (by positivity) (by positivity))

theorem column_continuous {S : Set W} {Y V : W → Path}
    (hy : ∀ w ∈ S, Extended p n e τ (last p e) (Y w))
    (hv : ∀ w ∈ S, Pulse p n e τ (Y w) a (V w))
    (hy₀ : ContinuousOn (fun w => Y w τ) S)
    (hv₀ : ContinuousOn (fun w => V w τ) S) :
    ContinuousOn (fun z : ℝ × W => V z.2 z.1) (launchSpan p e τ ×ˢ S) := by
  rintro ⟨t,w⟩ ⟨ht,hw⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv _ hw).cont
  let D := fun v => flowCost p l b C e * (‖V v τ-V w τ‖ + stepLength p e *
    (2*jacLip p l b C M * (flowCost p l b C e * ‖Y v τ-Y w τ‖) * (|a|+R)))
  have hc : ContinuousOn D S := continuousOn_const.mul ((hv₀.sub continuousOn_const).norm.add
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.mul
      (hy₀.sub continuousOn_const).norm)).mul continuousOn_const)))
  have hu : ContinuousOn (fun z : ℝ × W => D z.2 + ‖V w z.1-V w t‖) (launchSpan p e τ ×ˢ S) :=
    (hc.comp (continuousOn_snd (s := launchSpan p e τ ×ˢ S)) (fun _ hz => hz.2)).add
      ((((hv _ hw).cont.comp (continuousOn_fst (s := launchSpan p e τ ×ˢ S)) (fun _ hz => hz.1)).sub continuousOn_const).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd := hu (t,w) ⟨ht,hw⟩
  change Tendsto _ _ (𝓝 (D w + ‖V w t-V w t‖)) at hd
  rw [show D w = 0 by simp [D],sub_self,norm_zero,add_zero] at hd
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V w z.1) _).trans
    (add_le_add_left (d.column_change h (hy _ hz.2) (hy _ hw) (hv _ hz.2)
      (hv _ hw) hR hz.1) _)

end LaunchTime

end FoldManifolds

