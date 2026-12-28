module
public import Solution.History.Equation
public import Solution.Dynamics.Duhamel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exhaustion of equilibria, zero mean and rank preservation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {a Y L σ t : ℝ} {F : Phase → Phase} {u : History} {x : X} {n : ℕ}

theorem pastHigh_constant (hL : 0 < p.L) (x v : X) (hx : x 0 = 0)
    (hv : ∀ j, 0 < j → μ p j*x j = v j) (t : ℝ) :
    pastHigh p (fun _ => v) t = x := by
  have hm := μ_pos p hL (by decide : 0 < 1)
  have hc : HistBound 0 ‖v‖ (fun _ => v) := HistBound.const le_rfl v
  have he : pastHigh p (fun _ => v) t = pastHigh p (fun _ => v) 0 := rfl
  rw [he]
  apply eq_of_coords
  intro j
  rw [pastHigh_row hm hc le_rfl,Q_apply]
  rcases j with _|j
  · simp [hx]
  · have hp := μ_pos p hL (Nat.succ_pos j)
    simp only [Nat.succ_ne_zero,↓reduceIte,integral_mul_const,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hp),mul_zero,Real.exp_zero,
      neg_div_neg_eq,← hv _ (Nat.succ_pos j)]
    rw [one_div,inv_mul_cancel_left₀ hp.ne']

namespace HistForce
variable (h : HistForce p Y L σ F)
include h

theorem exhaust (hL : 0 < p.L) (hx : ‖x‖ ≤ Y) (hx₀ : x 0 = 0) (ha : (F (a,x)).1 = 0)
    (hv : ∀ j, 0 < j → μ p j*x j = (F (a,x)).2 j) :
    x = pastGraph p Y σ F a := by
  have hc : PastSolution p Y σ a F (fun _ => (a,x)) := by
    refine ⟨⟨_,HistBound.const h.gap.pos.le _⟩,fun _ => hx,?_⟩
    funext t
    apply Prod.ext
    · simp [pastMap,historyIntegral,pastLow,ha]
    · exact (zero_add _).trans (pastHigh_constant hL _ _ hx₀ hv t)
  exact congrArg (fun z : History => (z 0).2) (h.unique hc (h.orbit a))

theorem graph_norm (a : ℝ) : ‖pastGraph p Y σ F a‖ ≤ Y :=
  (h.orbit a).stays 0

theorem graph_mean (a : ℝ) : pastGraph p Y σ F a 0 = 0 := by
  have hu := h.orbit a
  rw [pastGraph,hu.high 0]
  exact pastHigh_zero (h.gap.pos.trans h.gap.alpha_lt) (h.forcing hu.growth.cont hu.stays).snd le_rfl

theorem retained (hf : ∀ x ∈ fluctuationSlab Y, P n (F x).2 = (F x).2) (a : ℝ) :
    P n (pastGraph p Y σ F a) = pastGraph p Y σ F a := by
  apply P_eq_iff.mpr
  intro j hj
  have hu := h.orbit a
  have hh := (h.forcing hu.growth.cont hu.stays).snd
  simp only [Function.comp_apply] at hh
  rw [pastGraph,hu.high 0,pastHigh_row (h.gap.pos.trans h.gap.alpha_lt) hh le_rfl]
  have hz (t : ℝ) : (F (pastOrbit p Y σ a F t)).2 j = 0 := P_eq_iff.mp (hf _ (hu.stays t)) j hj
  simp [Q_apply,hz]

theorem constant_graph (hf : ∀ b, (F (b,0)).2 = 0) (a : ℝ) :
    pastGraph p Y σ F a = 0 := by
  have hu := h.orbit a
  let u := pastOrbit p Y σ a F
  have hb (M : ℝ) (hm : 0 ≤ M) (hh : ∀ t, ‖(u t).2‖ ≤ M) :
      ∀ t, ‖(u t).2‖ ≤ L*M/(μ p 1) := by
    have hs : HistBound 0 (L*M) (fun t => (F (u t)).2) := by
      refine ⟨(h.forcing hu.growth.cont hu.stays).snd.cont,mul_nonneg h.lip.1 hm,fun t => ?_⟩
      have hv : ((u t).1,(0:X)) ∈ fluctuationSlab Y := by
        change ‖(0:X)‖ ≤ Y; rw [norm_zero]; exact h.radius
      have he := (norm_snd_le _).trans (h.bound _ (hu.stays t) _ hv)
      change ‖(F (u t)).2 - (F ((u t).1,0)).2‖ ≤ L * ‖u t-((u t).1,(0:X))‖ at he
      simp only [hf,sub_zero,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
        max_eq_right (norm_nonneg _)] at he
      simpa only [historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one] using
        he.trans (mul_le_mul_of_nonneg_left (hh t) h.lip.1)
    intro t
    have hi := pastHigh_norm (h.gap.pos.trans h.gap.alpha_lt) hs t
    simpa only [u,historyWeight,neg_zero,zero_mul,Real.exp_zero,mul_one,sub_zero,← hu.high] using hi
  let M := ⨆ t, ‖(u t).2‖
  have hv : ∀ t, ‖(u t).2‖ ≤ M :=
    fun t => le_ciSup (show BddAbove (Set.range fun t => ‖(u t).2‖) from
      ⟨Y,forall_mem_range.mpr fun t => hu.stays t⟩) t
  have hm := (norm_nonneg _).trans (hv 0)
  have hi : M ≤ L*M/μ p 1 := ciSup_le (hb _ hm hv)
  have h₀ := (le_div_iff₀ (h.gap.pos.trans h.gap.alpha_lt)).mp hi
  have h₁ : M ≤ 0 := by nlinarith [h.lip.2.trans h.gap.alpha_lt]
  exact norm_le_zero_iff.mp ((hv 0).trans h₁)

end HistForce


end FoldManifolds
