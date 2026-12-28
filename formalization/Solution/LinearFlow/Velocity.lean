module
public import Solution.LinearFlow.Primitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The time variation differentiates every compatible cutoff trajectory
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

variable {V H : Path}

theorem Evolution.zero_pair {d u : ℝ} (hy : Evolution p n e d u Y F) (hz : TimeCurve d u Z G)
    (hy₀ : Y d = 0) (hz₀ : Z d = 0) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hb : ∀ t ∈ Icc d u, ‖F t‖+‖G t‖ ≤ K*(‖Y t‖+‖Z t‖)) :
    EqOn Y 0 (Icc d u) := by
  have hc : ContinuousOn (fun t => ‖Y t‖+‖Z t‖) (Icc d u) :=
    hy.2.1.norm.add hz.value.norm
  have hi (r : ℝ) (hr : r ∈ Icc d u) :
      ‖Y r‖ + ‖Z r‖ ≤ 0 + ∫ t in d..r, K*(‖Y t‖+‖Z t‖) := by
    have hi := hy.majorized he hy.2.2.1.norm (fun _ _ => le_rfl) hr
    have hj := hz.norm hz.speed.norm (fun _ _ => le_rfl) hr
    rw [hy₀,norm_zero,zero_add] at hi
    rw [hz₀,sub_zero] at hj
    have hs : Icc d r ⊆ Icc d u := Icc_subset_Icc_right hr.2
    have hF := (hy.2.2.1.norm.mono hs).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hG := (hz.speed.norm.mono hs).intervalIntegrable_of_Icc (μ := volume) hr.1
    rw [zero_add]
    refine (add_le_add hi hj).trans ?_
    rw [← intervalIntegral.integral_add hF hG]
    exact intervalIntegral.integral_mono_on hr.1 (hF.add hG)
      (((hc.const_mul K).mono hs).intervalIntegrable_of_Icc hr.1) fun t ht => hb t (hs ht)
  intro t ht
  have hx := gronwall_integral hk hc hi ht
  rw [mul_zero] at hx
  exact norm_eq_zero.mp (le_antisymm ((le_add_of_nonneg_right (norm_nonneg _)).trans hx)
    (norm_nonneg _))

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
include h he

theorem time_chain (hv : TimeCurve (past p e) (last p e) Y V) (n : ℕ) :
    TimeCurve (past p e) (last p e) (evalForce p n e Y)
      (fun t => rhsJac p n e t (Y t) (1,V t)) := by
  refine ⟨h.eval_continuous he hv.value n,(h.jac_continuous he hv.value n).clm_apply
    (continuousOn_const.prodMk hv.speed),fun t ht => ?_⟩
  exact ((h.rhs_smooth he (Ioo_subset_Icc_self ht) n (Y t)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' _).prodMk (hv.derive _ ht))

theorem velocity (he' : e ≤ 1) (hy : Extended p n e (past p e) (last p e) Y)
    (hv : VarPath p n e Y 1 V)
    (hi : Compatible p e (Y (past p e)) (evalForce p n e Y (past p e)) (V (past p e))) :
    TimeCurve (past p e) (last p e) Y V := by
  let H := fun t => rhsJac p n e t (Y t) (1,V t)
  let Z := fun t => Y (past p e) + ∫ r in past p e..t, V r
  let G := fun t => evalForce p n e Y (past p e) + ∫ r in past p e..t, H r
  have hz : TimeCurve (past p e) (last p e) Z V :=
    TimeCurve.primitive hv.1 hv.2.1 _
  have hg : TimeCurve (past p e) (last p e) G H :=
    TimeCurve.primitive hv.1 hv.2.2.1 _
  have hz₀ : Z (past p e) = Y (past p e) := by simp [Z]
  have hg₀ : G (past p e) = evalForce p n e Y (past p e) := by simp [G]
  have ha := Evolution.antiderivative hv hz hg (by rw [hg₀,hz₀]; exact hi)
  have hb := hg.sub (h.time_chain he hz n)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.cont
  have hk := h.jacLip_nn
  have hl := h.lip_nonneg
  let D := 2*jacLip p l b C M * (1+|R|)
  have hd : 0 ≤ D := by unfold D; positivity
  refine hz.of_eq ?_
  have hx := (hy.evolution.full.difference ha).zero_pair hb (by rw [Pi.sub_apply,hz₀,sub_self])
    (by simp only [Pi.sub_apply,hg₀,evalForce,hz₀,sub_self]) he.1.le
      (show 0 ≤ 1+forceLip p l b C+D by positivity)
  suffices heq : EqOn (Y-Z) 0 (stepInterval p e) from fun _ hr => sub_eq_zero.mp (heq hr)
  apply hx
  intro t ht
  have h₁ : ‖evalForce p n e Y t-G t‖ ≤
      forceLip p l b C*‖Y t-Z t‖ + ‖G t-evalForce p n e Z t‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (evalForce p n e Z t) _).trans
      (add_le_add (h.strong he ht n _ _) (norm_sub_rev _ _).le)
  have h₂ : ‖H t-rhsJac p n e t (Z t) (1,V t)‖ ≤ D * ‖Y t-Z t‖ := by
    refine (h.change_norm he he' ht n (Y t) (Z t) (V t) 1).trans ?_
    unfold D
    rw [abs_one,mul_right_comm _ (1+|R|)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right ((hR _ ht).trans (le_abs_self R)) _)
      (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  simp only [Pi.sub_apply]
  nlinarith only [norm_nonneg (Y t-Z t),mul_nonneg (add_nonneg hl hd)
    (norm_nonneg (G t-evalForce p n e Z t))]

end ForceJets


end FoldManifolds
