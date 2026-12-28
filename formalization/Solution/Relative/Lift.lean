module
public import Solution.Relative.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling the whole direction after cancellation of its two components
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

theorem activeLow_twice (p : Data) (n : ℕ) (e : ℝ) (w : W) :
    activeLow p n e (activeLow p n e w) = activeLow p n e w := by
  simp only [activeLow_apply,low,clip_comm n (J p e),clip_idem]

theorem activeLow_high (p : Data) (n : ℕ) (e : ℝ) (w : W) :
    high p e (clip n (activeLow p n e w)) = 0 := by
  simp only [high,activeLow_apply,low,clip_comm n (J p e),clip_idem,sub_self,ext_zero]

theorem baseColumn_project (hs : StartSmooth p n e f) (hx : x ∈ jetDomain p e) (u : D) :
    baseColumn p n e f x (par u.fst (activeLow p n e u.snd)) = baseColumn p n e f x u := by
  rw [baseColumn_apply,baseColumn_apply,par_fst]
  congr 1
  have hh := starter_derivative hs hx.1.2 (wide_step hx.1)
  have hl := hh (par u.fst (activeLow p n e u.snd))
  rw [par_fst,par_snd,activeLow_twice] at hl
  exact hl.trans (hh u).symm

theorem split_column (P : Col) (u : D) :
    P u = u.fst • P (par 1 0) + P (par 0 u.snd) := by
  conv_lhs => rw [par_split u,map_add,map_smul]

theorem combine_columns {P Q : Col} {U : ℝ} (u : D) (he : e ∈ Ioc 0 1) (hu : 1 ≤ U)
    (hm : e*|u.fst| ≤ ‖P u‖) (hc : ‖P (par 1 0)‖ ≤ U+1)
    (ht : ‖Q (par 1 0)‖ ≤ e^10)
    (hl : U * ‖Q (par 0 u.snd)‖ ≤ e^10*‖P (par 0 u.snd)‖) :
    ‖Q u‖ ≤ 4*e^9*‖P u‖ := by
  have hp := he.1
  have hu' := zero_lt_one.trans_le hu
  have h₁ : ‖P (par 0 u.snd)‖ ≤ ‖P u‖+|u.fst| *(U+1) := by
    have hi := norm_sub_le (P u) (u.fst • P (par 1 0))
    conv_lhs at hi => rw [split_column P u,add_sub_cancel_left]
    rw [norm_smul,Real.norm_eq_abs] at hi
    exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) _)
  have h₂ : e*‖P (par 0 u.snd)‖ ≤ 3*U*‖P u‖ := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_le_mul_of_nonneg_right he.2 (norm_nonneg (P u)),
      mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ U+1),
      le_mul_of_one_le_left (norm_nonneg (P u)) hu]
  have h₃ : ‖Q (par 0 u.snd)‖ ≤ 3*e^9*‖P u‖ := by
    apply (mul_le_mul_iff_right₀ hu').mp
    linarith only [hl,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ e^9)]
  rw [split_column Q u]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [h₃,mul_le_mul_of_nonneg_left ht (abs_nonneg u.fst),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ e^9)]

/-- Approximate every starting vector with error relative to the resulting vector. -/
def RelativeSpan (P Q : Col) (η : ℝ) :=
  ∀ u, ∃ v, ‖Q v-P u‖ ≤ η*‖P u‖

theorem RecoveryPlan.relative_span (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
    {D₀ : ℝ} (hb : StartingCut p e (forceLip p l b C) D₀) (hx : x ∈ jetDomain p e)
    (ht : 1 ≤ x.fst) (hj : 2 ≤ J p e) (h₀ : 1 ≤ E₀)
    (hp : E₀ * (tailJetCost p l b C M H N E₀ * logLoss p (J p e)) *
      Real.exp (barrierExponent p (forceLip p l b C)/e) ≤ e^10)
    (hc : tailJetCost p l b C M H N E₀ * lateTimeCost p l b C e * logLoss p (J p e) ≤ e^10) :
    RelativeSpan (baseColumn p n e (S.m e n) x) (fderiv ℝ (lift n (S.m e n).ψ) x) (4*e^9) := by
  intro u
  let v := par u.fst (activeLow p n e u.snd)
  have hv : activeLow p n e v.snd = v.snd := activeLow_twice _ _ _ _
  refine ⟨v,?_⟩
  rw [q.from_base hx hv,← baseColumn_project q.base.smooth hx u,add_sub_cancel_left]
  refine combine_columns v ⟨q.chain.parameter.1,q.chain.initial.parameter.2.trans (by norm_num)⟩
    h₀ (q.base_mean hx v) (q.base_time hx ht)
    ((q.remainder_time hx hj ht le_rfl).trans hc) ?_
  rw [baseColumn_label]
  exact (mul_le_mul_of_nonneg_left (q.relative hb hx (activeLow_high _ _ _ u.snd))
    (zero_le_one.trans h₀)).trans (by
      simp only [← mul_assoc] at hp ⊢
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end FoldManifolds
