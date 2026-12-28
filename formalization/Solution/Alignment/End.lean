module
public import Solution.Alignment.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the continuation estimate to all levels after the initial band
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}

def clockGain (z : Corridor q) (c : ℝ) := initialGain p q.l q.b q.C c / z.c
def bandGain (z : Corridor q) (c : ℝ) :=
  initialGain p q.l q.b q.C c + (2*baseSlope p+2)*clockGain z c
def startGain (z : Corridor q) (c : ℝ) :=
  1+max (rowLoss p q.l q.b q.C) (max (clockGain z c) (bandGain z c))

theorem strip_gains (z : Corridor q) (hg : StripGain p q.l q.b q.C D₀ c) :
    1 ≤ initialGain p q.l q.b q.C c ∧ 0 < clockGain z c ∧
    initialGain p q.l q.b q.C c ≤ bandGain z c ∧
    max (rowLoss p q.l q.b q.C) (max (clockGain z c) (bandGain z c)) < startGain z c := by
  have hi := hg.one q.domain.length
  have hh : 0 < clockGain z c := div_pos (one_pos.trans_le hi) z.positive
  exact ⟨hi,hh,le_add_of_nonneg_right (mul_nonneg (by linarith [q.block.tests.sections.slope]) hh.le),
    lt_add_of_pos_left _ one_pos⟩

theorem FlightPair.band (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (he : e ≤ D₀) (hc : StripGain p q.l q.b q.C D₀ c)
    (hh : speedBound p q.l q.b q.C a r ≤ 1)
    (hv : v ∈ Icc (3*a/e) (8*a/e)) (hv' : v' ∈ Icc (3*a/e) (8*a/e))
    (ht : |e*(v'-v)| ≤ clockGain z c*Δ) :
    ‖obs p s (Y v-Z v')‖ ≤ bandGain z c*Δ := by
  have hi := h.initial he hc (Icc_subset_Icc_left h.first.positive_start.le hv)
  have h₁ := h.second.fast_band hv hv'
  have h₂ := h.second.slow_band hh
    (Icc_subset_Icc_right (h.second.left.le.trans h.second.exit.2.le) hv)
    (Icc_subset_Icc_right (h.second.left.le.trans h.second.exit.2.le) hv')
  have hz := pair_norm_le (Z v'-Z v)
  rw [fast_sub,slow_sub] at hz
  rw [norm_sub_rev (Z v')] at hz
  rw [← sub_add_sub_cancel (Y v) (Z v) (Z v'),show obs p s (Y v-Z v+(Z v-Z v')) =
    obs p s (Y v-Z v)+obs p s (Z v-Z v') from by
      simp only [obs,WithLp.add_fst,WithLp.add_snd,lower_add _ h.pair.order.2,pt_add]]
  refine (norm_add_le _ _).trans ((add_le_add hi ((norm_obs_le p h.pair.order.2 _).trans hz)).trans ?_)
  unfold bandGain
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ht q.block.tests.sections.slope.le,ht]

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

variable (M₀ : Margin z a r ι P₀' N H)
include M₀

variable (hj : ComparisonStart p n q.l q.b q.C s e Δ r H τ τ' W₀ Y Z φ)
include hj

theorem bound (hv : v ∈ Icc τ t) :
    |timeSlip e φ v| ≤ W₀*Real.exp (H*(2*p.b)) ∧
    ‖obs p s (Y v-Z (φ v))‖ ≤ (N+P₀'+4)*(W₀*Real.exp (H*(2*p.b))) := by
  have hi := h.weight_size M₀.weight hj.pos.le hv
  have hw := h.all M₀ hj hv
  refine ⟨hw.late.trans hi.2,(observed_sum _ _ _ _).trans ?_⟩
  have hx := h.pair.measure_fast q.domain (h.low_time hv) (h.high_time hv)
  have hy := h.slow_size M₀ hv (hi.2.trans hj.small) (hj.loss.trans hi.1) hw
  have hp : 0 ≤ N+P₀'+4 := by linarith [M₀.slow,M₀.fast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi.2 hp)
  have hh : ‖seen p n s ((Y v).fst-(Z (φ v)).fst)‖ ≤ N*earlyWeight H e τ τ' W₀ φ v := hw.fast
  linarith only [hx,hy,hh,hj.loss,hi.1]

end Aligned

end FoldManifolds

