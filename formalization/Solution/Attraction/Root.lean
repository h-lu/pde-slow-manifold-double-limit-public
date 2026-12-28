module
public import Solution.Shadow.Match
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A rate of fast attraction dominating any fixed multiple of the remaining slow time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {f B : ℝ → ℝ} {A V L d D₀ a v b s t T u e δ σ c r H R K : ℝ}

namespace ScalarSections
variable (q : ScalarSections p A V B)
include q

theorem curve_derivative (ha : |a| < A) :
    fu p.R (a,B a,0) + deriv B a * fv p.R (a,B a,0) = 0 := by
  have hi := q.graph a (abs_le.mp ha.le)
  have hd := (hi.2.1.differentiableAt (by norm_num)).hasDerivAt
  have hf := (hi.2.2.2 _ (abs_le.mp hi.1.le)).1
  have hz : dFast p.R (a,B a,0) (1,deriv B a,0) = 0 := by
    apply ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
      (f := fun a => (a,B a,(0:ℝ)))
      ((hasDerivAt_id _).prodMk (hd.prodMk (hasDerivAt_const _ _)))).unique
    refine (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (abs_lt.mp ha).1 (abs_lt.mp ha).2] with s hs
    have hh := q.graph _ hs
    exact (hh.2.2.2 _ (abs_le.mp hh.1.le)).2.1.mpr rfl
  rw [show ((1:ℝ),deriv B a,(0:ℝ)) = eU + deriv B a • eV by simp [eU,eV],
    map_add,map_smul] at hz
  exact hz

theorem supporting_slope (hr : Admissible p.R) (ha : |a| < A) (hn : a < 0) :
    B a < a * deriv B a ∧ deriv B a < 0 := by
  have hz : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith [q.horizontal_pos],q.horizontal_pos.le⟩
  have h₁ := abs_le.mp ha.le
  have hd := ((q.graph _ h₁).2.1.differentiableAt (by norm_num)).hasDerivAt
  have hi := q.convex.lt_slope_of_hasDerivAt h₁ hz hn hd
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hn),(q.bottom hr).1] at hi
  have h₂ : B a < a*deriv B a := by linarith
  have hh := (q.nonneg hr h₁).trans_lt h₂
  exact ⟨h₂,lt_of_not_ge (fun hn' => hh.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le hn'))⟩

theorem root_stable (hr : Admissible p.R) (ha : |a| < A) (hn : a < 0) :
    fu p.R (a,B a,0) < 0 := by
  have hi := q.graph a (abs_le.mp ha.le)
  have hf := (hi.2.2.2 _ (abs_le.mp hi.1.le)).2.2 rfl
  linarith [q.curve_derivative ha,mul_pos_of_neg_of_neg (q.supporting_slope hr ha hn).2 hf]

theorem rate_germ (hr : Admissible p.R) (hD : 0 < D₀)
    (hd : 0 < d) (hd' : d < A) (ha : a ∈ Icc (-d) 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,0),
      z.1 ∈ Icc (-d) 0 → 0 < z.2 → z.2 ≤ B z.1 →
        fu p.R (z.1,B z.1,0) < -(D₀*z.2) := by
  have hi : |a| < A := (abs_le.mpr ⟨ha.1,ha.2.trans hd.le⟩).trans_lt hd'
  have hb := q.graph a (abs_le.mp hi.le)
  have hf := hb.2.2.2 _ (abs_le.mp hb.1.le)
  let X := fun z : ℝ × ℝ => (z.1,B z.1,(0:ℝ))
  have hc : ContinuousAt X (a,0) :=
    continuousAt_fst.prodMk ((hb.2.1.continuousAt.comp continuousAt_fst).prodMk continuousAt_const)
  have hj := (hf.1.continuousAt_fderiv (by simp)).comp (f := X) hc
  rcases ha.2.eq_or_lt with h|h
  · subst a
    have hv : ContinuousAt (fun z => fv p.R (X z)) (0,0) := hj.clm_apply continuousAt_const
    have hx : ContinuousAt (fun z : ℝ × ℝ => z.1*D₀) (0,0) := by fun_prop
    filter_upwards [hv.eventually_lt hx (by rw [zero_mul]; exact hf.2.2 rfl)]
      with z hz h₀ hp he
    have hn : z.1 < 0 := h₀.2.lt_of_ne (fun h' => by
      rw [h',(q.bottom hr).1] at he; exact hp.not_ge he)
    have hi' := (abs_le.mpr ⟨h₀.1,h₀.2.trans hd.le⟩).trans_lt hd'
    have hs := q.supporting_slope hr hi' hn
    have hh := mul_lt_mul_of_neg_left hz hs.2
    dsimp only [X] at hh
    linarith only [q.curve_derivative hi',hh,mul_lt_mul_of_pos_left (he.trans_lt hs.1) hD]
  · have hu : ContinuousAt (fun z => fu p.R (X z)) (a,0) := hj.clm_apply continuousAt_const
    have hz : ContinuousAt (fun z : ℝ × ℝ => -(D₀*z.2)) (a,0) := by fun_prop
    filter_upwards [hu.eventually_lt hz (by simpa only [mul_zero,neg_zero] using q.root_stable hr hi h)] with z hz' _ _ _ using hz'

theorem rate (hr : Admissible p.R) (hD : 0 < D₀) (hd : 0 < d) (hd' : d < A) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a ∈ Icc (-d) 0, s ≤ B a →
      fu p.R (a,B a,0) < -(D₀*s) := by
  have hh := compact_uniform (isCompact_Icc (a := -d) (b := 0)) 0
    (P := fun z : ℝ × ℝ => z.1 ∈ Icc (-d) 0 → 0 < z.2 → z.2 ≤ B z.1 →
      fu p.R (z.1,B z.1,0) < -(D₀*z.2)) (fun _ ha => q.rate_germ hr hD hd hd' ha)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s hs h₀ a ha using hs a ha ha h₀

end ScalarSections

end FoldManifolds
