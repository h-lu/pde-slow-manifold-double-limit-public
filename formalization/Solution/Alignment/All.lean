module
public import Solution.Alignment.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison between complete stopped trajectories, with aligned means on the final interval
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

structure MatchScale (z : Corridor q) (a r D₀ ι c P₀' N H : ℝ) : Prop extends
    Margin z a r ι P₀' N H, StripGain p q.l q.b q.C D₀ c where
  age : 0 < a
  positive : 0 < r

def offsetGain (z : Corridor q) (c H : ℝ) := startGain z c * Real.exp (H*(2*p.b))
def alignGain (z : Corridor q) (c H P₀' N : ℝ) :=
  max (bandGain z c) ((N+P₀'+4)*offsetGain z c H)

def CloseInputs (z : Corridor q) (a r c H Δ : ℝ) :=
  0 < Δ ∧ clockGain z c*Δ < a ∧ offsetGain z c H*Δ ≤ r

namespace MatchScale
variable (h : MatchScale z a r D₀ ι c P₀' N H)
include h

theorem gains : 1 ≤ bandGain z c ∧ 1 < startGain z c ∧ 0 < offsetGain z c H ∧
    1 ≤ alignGain z c H P₀' N := by
  obtain ⟨hi,_,hb,hs⟩ := strip_gains z h.toStripGain
  have hh := ((hi.trans hb).trans (le_max_right (clockGain z c) _)).trans
    (le_max_right (rowLoss p q.l q.b q.C) _) |>.trans_lt hs
  exact ⟨hi.trans hb,hh,mul_pos (one_pos.trans hh) (Real.exp_pos _),(hi.trans hb).trans
    (le_max_left _ _)⟩

theorem local_bound : ∃ D > 0, ∀ Δ ∈ Ioc 0 D, CloseInputs z a r c H Δ := by
  obtain ⟨D,hD,h₁,h₂⟩ := ((show ∀ᶠ D in 𝓝[>] (0:ℝ), 0 < D from self_mem_nhdsWithin).and
    ((tiny_mul (clockGain z c) h.age).and (tiny_mul (offsetGain z c H) h.positive))).exists
  have hc := (strip_gains z h.toStripGain).2.1
  exact ⟨D,hD,fun _ hΔ => ⟨hΔ.1,(mul_le_mul_of_nonneg_left hΔ.2 hc.le).trans_lt h₁,
    (mul_le_mul_of_nonneg_left hΔ.2 h.gains.2.2.1.le).trans h₂.le⟩⟩

end MatchScale

namespace FlightPair
variable (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
  (M₀ : MatchScale z a r D₀ ι c P₀' N H)
include h M₀

theorem comparison_start (he : e ≤ D₀) (hc : CloseInputs z a r c H Δ) :
    ∃ τ' ∈ Ioc (3*a/e) (5*a/e), ∃ φ,
      Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ (4*a/e) τ' φ ∧
      |e*(τ'-4*a/e)| ≤ clockGain z c*Δ ∧
      ComparisonStart p n q.l q.b q.C s e Δ r H (4*a/e) τ' (startGain z c*Δ) Y Z φ := by
  have hp := h.first.rate
  have ha := h.first.age
  have h₁ := hc.2.1
  unfold clockGain at h₁
  rw [div_mul_eq_mul_div,div_lt_iff₀ z.positive,mul_comm a] at h₁
  obtain ⟨v,hv,φ,hφ,hd⟩ := h.same_mean he M₀.toStripGain h₁.le
  rw [timeSlip,hφ.change.left] at hd
  have hi := abs_lt.mp (hd.trans_lt hc.2.1)
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hi
  have h₃ : 3*a/e < v := (div_lt_iff₀ hp).mpr (by linarith [hi.1])
  refine ⟨v,⟨h₃,hv.2⟩,φ,hφ,hd,?_⟩
  have h₄ : 4*a/e ∈ Icc (3*a/e) (8*a/e) :=
    ⟨div_le_div_of_nonneg_right (by linarith) hp.le,div_le_div_of_nonneg_right (by linarith) hp.le⟩
  have hv' : v ∈ Icc (3*a/e) (8*a/e) :=
    ⟨hv.1,hv.2.trans (div_le_div_of_nonneg_right (by linarith) hp.le)⟩
  have hs := h.band he M₀.toStripGain M₀.wave h₄ hv' hd
  obtain ⟨_,_,hb,hg⟩ := strip_gains z M₀.toStripGain
  obtain ⟨hr,hg'⟩ := max_lt_iff.mp hg
  obtain ⟨hh,hb'⟩ := max_lt_iff.mp hg'
  have hΔ := hc.1
  refine ⟨mul_pos (one_pos.trans M₀.gains.2.1) hΔ,?_,mul_le_mul_of_nonneg_right hr.le hΔ.le,?_,?_,?_⟩
  · rw [mul_right_comm]; exact hc.2.2
  · rw [timeSlip,hφ.change.left]; exact hd.trans_lt (mul_lt_mul_of_pos_right hh hΔ)
  · rw [fastDiff,Function.comp_apply,hφ.change.left]
    exact (seen_bound _ _ _ _).trans_lt (((observed_components p s _ _).1.trans hs).trans_lt
      (mul_lt_mul_of_pos_right hb' hΔ))
  have hw : min (4*a/e) v ∈ Icc 0 (8*a/e) := ⟨h.first.positive_start.le.trans
    (le_min h₄.1 hv.1),(min_le_left _ _).trans h₄.2⟩
  have hy := h.initial he M₀.toStripGain hw
  rw [slowDiff,h.pair.clock_eq (Icc_subset_Icc_right (h.first.left.le.trans h.first.exit.2.le) hw)
    (Icc_subset_Icc_right (h.second.left.le.trans h.second.exit.2.le) hw)]
  exact (seen_bound _ _ _ _).trans_lt (((observed_components p s _ _).2.trans hy).trans_lt
    (mul_lt_mul_of_pos_right (hb.trans_lt hb') hΔ))

end FlightPair


structure MatchedTimes (p : Data) (e a s t t' D₀ D₁ : ℝ) (Y Z : Path) (φ : ℝ → ℝ) : Prop where
  change : TimeChange 0 t 0 t' φ
  distance : ∀ v ∈ Icc 0 t, ‖obs p s (Y v-Z (φ v))‖ ≤ D₀
  slip : ∀ v ∈ Icc (4*a/e) t, |timeSlip e φ v| ≤ D₁
  mean : ∀ v ∈ Icc (4*a/e) t, aMean (Y v) = aMean (Z (φ v))

theorem FlightPair.matches (h : FlightPair z a r D₀ ι e n m Y Z t u t' u' s Δ)
    (M₀ : MatchScale z a r D₀ ι c P₀' N H) (he : e ≤ D₀) (hc : CloseInputs z a r c H Δ) :
    ∃ φ, MatchedTimes p e a s t t' (alignGain z c H P₀' N*Δ) (offsetGain z c H*Δ) Y Z φ := by
  obtain ⟨v,hv,φ,hφ,hd,hj⟩ := h.comparison_start M₀ he hc
  have ha := h.first.age
  have hp := h.first.rate
  have h₃ : 3*a/e < 4*a/e := (div_lt_div_iff_of_pos_right hp).mpr (by linarith)
  have h₄ : 4*a/e ≤ 8*a/e := div_le_div_of_nonneg_right (by linarith) hp.le
  have h₅ : 5*a/e ≤ 8*a/e := div_le_div_of_nonneg_right (by linarith) hp.le
  obtain ⟨ψ,hψ,hψ'⟩ := TimeChange.line h₃ hv.1 e
  obtain ⟨θ₀,hθ,hθ₁,hθ₂⟩ := (TimeChange.refl h.first.positive_start.le).splice hψ
  obtain ⟨χ,hχ,hχ₁,hχ₂⟩ := hθ.splice hφ.change
  have hw (x) (hx : x ∈ Icc (4*a/e) t) :
      |timeSlip e χ x| ≤ offsetGain z c H*Δ ∧
        ‖obs p s (Y x-Z (χ x))‖ ≤ (N+P₀'+4)*offsetGain z c H*Δ := by
    rw [timeSlip,hχ₂ hx,offsetGain,mul_assoc (N+P₀'+4),mul_right_comm (startGain _ _) (Real.exp _)]
    exact hφ.bound M₀.toMargin hj hx
  refine ⟨χ,hχ,fun x hx => ?_,fun _ hx => (hw _ hx).1,fun x hx => ?_⟩
  · rcases le_total (4*a/e) x with hs|hs
    · exact (hw _ ⟨hs,hx.2⟩).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.1.le)
    rw [hχ₁ (show x ∈ Icc 0 (4*a/e) from ⟨hx.1,hs⟩)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.1.le)
    rcases le_total x (3*a/e) with h₁|h₁
    · rw [hθ₁ (show x ∈ Icc 0 (3*a/e) from ⟨hx.1,h₁⟩)]
      exact (h.initial he M₀.toStripGain ⟨hx.1,hs.trans h₄⟩).trans
        (mul_le_mul_of_nonneg_right (strip_gains z M₀.toStripGain).2.2.1 hc.1.le)
    have hi : x ∈ Icc (3*a/e) (4*a/e) := ⟨h₁,hs⟩
    rw [hθ₂ hi]
    exact h.band he M₀.toStripGain M₀.wave (Icc_subset_Icc_right h₄ hi)
      (Icc_subset_Icc_right (hv.2.trans h₅) (hψ.maps hi)) ((hψ' _ hi).trans hd)
  · rw [hχ₂ hx]; exact hφ.equal _ hx


end FoldManifolds
