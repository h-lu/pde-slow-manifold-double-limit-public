module
public import Solution.Attraction.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential tracking up to and beyond both first crossings
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

theorem CutDomain.growth_after (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hy : Extended p n e 0 (horizon p e) (Y-meanPath p e))
    (hz : Extended p n e 0 (horizon p e) (Z-meanPath p e))
    (hs : 0 ≤ s) (ht : t ∈ Icc s (horizon p e)) :
    ‖Y t-Z t‖ ≤ Real.exp (forceLip p l b C*(t-s))*‖Y s-Z s‖ := by
  have hh := (hy.evolution.difference hz.evolution).restrict hs (ht.1.trans ht.2) le_rfl
  have hi := hh.gain he.1.le h.lip_nonneg (fun u hu =>
    h.strong he (h.horizon_steps he.1 ⟨hs.trans hu.1,hu.2⟩) n _ _) ht
  simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using hi

namespace TrackPlan
variable (q : TrackPlan p l K b C M H)
variable {v' : ℝ}

def factor := 2*(q.L/q.a)
def exponent := q.a*p.b/8
def rate := q.a/16
def follow := shadowFactor p q.a q.costN * (q.L/q.a)

theorem factor_pos : 0 < q.factor :=
  mul_pos (by norm_num) (div_pos q.crossing.test.rate q.band.stable)

theorem exponent_pos : 0 < q.exponent :=
  div_pos (mul_pos q.band.stable q.band.sections.1) (by norm_num)

theorem rate_pos : 0 < q.rate := div_pos q.band.stable (by norm_num)

theorem after_gain (he : 0 < e) (ht : t ≤ passageEnd p q.σ e) :
    forceLip p l b C*(t-stableEnd p q.σ e)+-(q.a/2)*stableEnd p q.σ e ≤ -q.exponent/e := by
  have hh := mul_le_mul_of_nonneg_left ht q.adjust.force.lip_nonneg
  have hi := mul_lt_mul_of_pos_left q.band.small.2 q.band.stable
  apply le_trans (b := forceLip p l b C*(passageEnd p q.σ e-stableEnd p q.σ e)+
    -(q.a/2)*stableEnd p q.σ e) (by linarith only [hh])
  unfold passageEnd stableEnd exponent
  field_simp
  linarith only [hi,q.cost]

theorem rate_le (he : 0 < e) (ht : t ≤ passageEnd p q.σ e) :
    -q.exponent/e ≤ -q.rate*t := by
  have ht' := (le_div_iff₀ he).mp ht
  rw [div_le_iff₀ he,exponent,rate]
  linarith only [mul_le_mul_of_nonneg_left ht' q.band.stable.le,
    mul_lt_mul_of_pos_left q.band.small.2 q.band.stable]

variable {q}
theorem Match.late (h : q.Match n e m w X₀ z Y t v v') (he : q.Small e)
    (ht : u ∈ Icc (stableEnd p q.σ e) (passageEnd p q.σ e)) :
    ‖Y u-FoldManifolds.leaf m z u‖ ≤ q.factor*Real.exp (-q.exponent/e)*‖X₀-Hgraph m w‖ := by
  have h₀ := q.band.stable_pos he.1.1
  have h₁ := h.early.bound _ (right_mem_Icc.mpr h₀.le)
  have hu := (q.band.passage_test he.1.1).trans (testEnd_mem q.adjust.force.entry he.1.1).2
  have h₂ := q.adjust.force.growth_after ⟨he.1.1,he.1.2.trans q.crossing.entry⟩
    h.physical.path h.leaf.path h₀.le ⟨ht.1,ht.2.trans hu.le⟩
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (q.after_gain he.1.1 ht.2)) q.factor_pos.le)
    (norm_nonneg _))
  rw [Real.exp_add,factor]
  ring

theorem Match.uniform (h : q.Match n e m w X₀ z Y t v v') (he : q.Small e)
    (ht : u ∈ Icc 0 (passageEnd p q.σ e)) :
    ‖Y u-FoldManifolds.leaf m z u‖ ≤ q.factor*Real.exp (-q.rate*u)*‖X₀-Hgraph m w‖ := by
  rcases le_total (stableEnd p q.σ e) u with hh|hh
  · exact (h.late he ⟨hh,ht.2⟩).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (q.rate_le he.1.1 ht.2)) q.factor_pos.le)
      (norm_nonneg _))
  refine (h.early.bound _ ⟨ht.1,hh⟩).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show -(q.a/2) ≤ -q.rate by unfold rate; linarith [q.band.stable]) ht.1)) q.factor_pos.le)
    (norm_nonneg _))
  unfold factor
  ring

end TrackPlan

end FoldManifolds
