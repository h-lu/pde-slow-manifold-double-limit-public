module
public import Solution.Threshold.Sequences
public import Solution.Window.Budget
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A smooth, nonzero feedback flat at the fold parameter
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

def withFeedback (q₀ a : ℝ) (g : Scalar) : Reaction := ⟨(quadratic q₀).f, a • g⟩

theorem withFeedback_admissible (q₀ a : ℝ) {g : Scalar} (hg : ContDiff ℝ ∞ g) :
    Admissible (withFeedback q₀ a g) := by
  obtain ⟨b,hb,hs,hf⟩ := quadratic_admissible q₀
  refine ⟨b,hb,fun x hx => ⟨(hs x hx).1,?_⟩,hf⟩
  exact (contDiff_const.smul hg).contDiffAt

theorem feedback_near (l : ℕ) {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ) (q₀ : ℝ)
    {g : Scalar} (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Near l b δ (withFeedback q₀ a g) (quadratic q₀) := by
  have hs : SmoothOnBox ⟨0,g⟩ b := fun _ _ => ⟨contDiffAt_const,hg.contDiffAt⟩
  obtain ⟨C,hC⟩ := hs.budget hb l
  have hc := hC.2.1
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (div_pos hd hc)).filter_mono
    nhdsWithin_le_nhds] with a ha ha'
  have hp : 0 < a := ha
  constructor
  · exact fun x hx =>
      ⟨(quadratic_smooth q₀ b x hx).1,(contDiff_const.smul hg).contDiffAt⟩
  intro x hx k hk
  have hm := hC.2.2.2 x hx k hk
  change ‖iteratedFDeriv ℝ k ((quadratic q₀).f - (quadratic q₀).f) x‖ +
    ‖iteratedFDeriv ℝ k (a • g - 0) x‖ < δ
  rw [sub_self,sub_zero,iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,zero_add] at hm ⊢
  exact (mul_le_mul_of_nonneg_left hm hp.le).trans_lt ((lt_div_iff₀ hc).mp ha')

theorem Rich.feedback {K : Set Reaction} {l : ℕ} (h : Rich l K) {q₀ : ℝ} (hq : q₀ = 0 ∨ q₀ = 2)
    {g : Scalar} (hg : ContDiff ℝ ∞ g) : ∀ᶠ a in 𝓝[>] (0:ℝ), withFeedback q₀ a g ∈ K := by
  obtain ⟨_,m,_,b,hb,δ,hd,hK⟩ := h
  filter_upwards [feedback_near m hb hd q₀ hg] with a ha
  apply hK _ (withFeedback_admissible _ _ hg)
  rcases hq with rfl|rfl
  · exact .inl ha
  · exact .inr ha

/-- The two smooth extensions by zero compose to give decay comparable with
exp(−J) without interpolating separately along each subsequence. -/
def flatCoefficient (B a e : ℝ) : ℝ :=
  a * expNegInvGlue (expNegInvGlue (e/B))

theorem smooth_flatCoefficient (B a : ℝ) : ContDiff ℝ ∞ (flatCoefficient B a) := by
  have ht : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  exact contDiff_const.mul (ht.comp (ht.comp (by fun_prop :
    ContDiff ℝ ∞ (fun e : ℝ => e/B))))

theorem flatCoefficient_zero {B : ℝ} (hB : 0 < B) (a : ℝ) {e : ℝ} (he : e ≤ 0) :
    flatCoefficient B a e = 0 := by
  rw [flatCoefficient,expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg he hB.le),
    expNegInvGlue.zero,mul_zero]

theorem flatCoefficient_jets {B : ℝ} (hB : 0 < B) (a : ℝ) (j : ℕ) :
    iteratedDeriv j (flatCoefficient B a) 0 = 0 := by
  have hc := (smooth_flatCoefficient B a).continuous_iteratedDeriv j (by simp)
  have he : iteratedDeriv j (flatCoefficient B a) =ᶠ[𝓝[<] (0:ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have ht : flatCoefficient B a =ᶠ[𝓝 e] (0 : ℝ → ℝ) := by
      filter_upwards [eventually_lt_nhds (show e < 0 from he)] with u hu
      exact flatCoefficient_zero hB a hu.le
    simpa using ht.iteratedDeriv_eq j
  exact tendsto_nhds_unique (hc.continuousAt.continuousWithinAt) (tendsto_const_nhds.congr' he.symm)

theorem flatCoefficient_value {B e : ℝ} (hB : 0 < B) (he : 0 < e) (a : ℝ) :
    flatCoefficient B a e = a * Real.exp (-Real.exp (B/e)) := by
  have h₁ := div_pos he hB
  rw [flatCoefficient,expNegInvGlue,ite_eq_right (not_le.mpr (expNegInvGlue.pos_of_pos h₁)),
    expNegInvGlue,ite_eq_right (not_le.mpr h₁),inv_div,Real.exp_neg (B/e),inv_inv]

theorem flatCoefficient_bounds (p : Data) (hB : 0 < p.B) {a e : ℝ} (he : 0 < e)
    (ha : a ∈ Ioc 0 (Real.exp (-1))) :
    a * Real.exp (-(J p e:ℝ)) ≤ flatCoefficient p.B a e ∧
      flatCoefficient p.B a e ≤ Real.exp (-(J p e:ℝ)) := by
  rw [flatCoefficient_value hB he]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (J_lower p e))) ha.1.le
  · refine (mul_le_mul_of_nonneg_right ha.2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold J
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (p.B/e)).le]

def flatReaction (B a : ℝ) :=
  withFeedback 2 a (fun x => flatCoefficient B 1 x.2.2 * x.2.1^2)

theorem flatReaction_pair {B : ℝ} (hB : 0 < B) (a : ℝ) : FlatPair (flatReaction B a) := by
  refine ⟨rfl,flatCoefficient B a,smooth_flatCoefficient B a,flatCoefficient_jets hB a,?_⟩
  intro x
  simp [flatReaction,withFeedback,flatCoefficient,mul_assoc]

theorem Rich.fixed_flat_pair {K : Set Reaction} {l : ℕ} (h : Rich l K)
    {B : ℝ} (hB : 0 < B) :
    ∃ a ∈ Ioc 0 (Real.exp (-1)), flatReaction B a ∈ K ∧ FlatPair (flatReaction B a) := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => flatCoefficient B 1 x.2.2 * x.2.1^2) :=
    ((smooth_flatCoefficient B 1).comp (by fun_prop :
      ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.2))).mul (by fun_prop)
  obtain ⟨a,ha,ha'⟩ := ((h.feedback (Or.inr rfl) hs).and
    (show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc 0 (Real.exp (-1)) from Ioc_mem_nhdsGT
      (Real.exp_pos _))).exists
  exact ⟨a,ha',ha,flatReaction_pair hB a⟩

theorem Rich.constant_pair {K : Set Reaction} {l : ℕ} (h : Rich l K) :
    ∃ a > 0, withFeedback 0 a (fun x => x.2.1^2) ∈ K := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.1^2) := by fun_prop
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (h.feedback (Or.inl rfl) hs)).exists

end FoldManifolds
