module
public import Solution.Launch.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Speed on a closed launch interval with compatible initial data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

namespace LaunchTime
variable (d : LaunchTime p e τ) (h : ForceJets p l K b C M)
include d h

theorem time_chain (hv : TimeCurve τ (last p e) Y V) (n : ℕ) :
    TimeCurve τ (last p e) (evalForce p n e Y)
      (fun t => rhsJac p n e t (Y t) (1,V t)) := by
  refine ⟨(h.force_continuous d.small n).comp (f := fun t => (t,Y t))
      (continuousOn_id.prodMk hv.value) (fun _ ht => ⟨d.range ht,trivial⟩),(d.jacobian h hv.value n).clm_apply
    (continuousOn_const.prodMk hv.speed),fun t ht => ?_⟩
  exact ((h.rhs_smooth d.small (d.range (Ioo_subset_Icc_self ht)) n (Y t)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' _).prodMk (hv.derive _ ht))

theorem velocity (hy : Extended p n e τ (last p e) Y)
    (hv : Pulse p n e τ Y 1 V)
    (hi : Compatible p e (Y τ) (evalForce p n e Y τ) (V τ)) :
    TimeCurve τ (last p e) Y V := by
  let H := fun t => rhsJac p n e t (Y t) (1,V t)
  let Z := fun t => Y τ + ∫ r in τ..t, V r
  let G := fun t => evalForce p n e Y τ + ∫ r in τ..t, H r
  have hz : TimeCurve τ (last p e) Z V :=
    TimeCurve.primitive hv.1 hv.2.1 _
  have hg : TimeCurve τ (last p e) G H :=
    TimeCurve.primitive hv.1 hv.2.2.1 _
  have hz₀ : Z τ = Y τ := by simp [Z]
  have hg₀ : G τ = evalForce p n e Y τ := by simp [G]
  have ha := Evolution.antiderivative hv hz hg (by rw [hg₀,hz₀]; exact hi)
  have hb := hg.sub (d.time_chain h hz n)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.cont
  have hk := h.jacLip_nn
  have hl := h.lip_nonneg
  let D := 2*jacLip p l b C M * (1+|R|)
  have hd : 0 ≤ D := by unfold D; positivity
  refine hz.of_eq ?_
  have hx := (hy.evolution.full.difference ha).zero_pair hb (by rw [Pi.sub_apply,hz₀,sub_self])
    (by simp only [Pi.sub_apply,hg₀,evalForce,hz₀,sub_self]) d.small.1.le
      (show 0 ≤ 1+forceLip p l b C+D by positivity)
  suffices heq : EqOn (Y-Z) 0 (launchSpan p e τ) from fun _ hr => sub_eq_zero.mp (heq hr)
  apply hx
  intro t ht
  have h₁ : ‖evalForce p n e Y t-G t‖ ≤
      forceLip p l b C*‖Y t-Z t‖ + ‖G t-evalForce p n e Z t‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (evalForce p n e Z t) _).trans
      (add_le_add (h.strong d.small (d.range ht) n _ _) (norm_sub_rev _ _).le)
  have h₂ : ‖H t-rhsJac p n e t (Z t) (1,V t)‖ ≤ D * ‖Y t-Z t‖ := by
    refine (h.change_norm d.small d.one (d.range ht) n (Y t) (Z t) (V t) 1).trans ?_
    unfold D
    rw [abs_one,mul_right_comm _ (1+|R|)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right ((hR _ ht).trans (le_abs_self R)) _)
      (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  simp only [Pi.sub_apply]
  nlinarith only [norm_nonneg (Y t-Z t),mul_nonneg (add_nonneg hl hd)
    (norm_nonneg (G t-evalForce p n e Z t))]

end LaunchTime

end FoldManifolds

