module
public import Solution.Capture.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform O(ε) capture after one additional unit of positive age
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
variable {f₀ f₁ : ℝ → X}

namespace PreparedModel
variable (q : PreparedModel p)

def gapRadius := q.block.Z + q.block.Y
def gapGain := 1 + q.loadCost/(μ p 1/2)
def meanGain := 1 + (compositionBound p q.b q.C q.l + compositionLip p q.b q.C q.l*q.gapGain)

include q in
theorem rate_pos : 0 < μ p 1/2 := half_pos (μ_pos _ q.domain.length Nat.one_pos)

theorem gapGain_pos : 0 < q.gapGain :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg q.load_nn q.rate_pos.le)

theorem meanGain_pos : 0 < q.meanGain :=
  add_pos_of_pos_of_nonneg one_pos (add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (compositionLip_nonneg _ _ _ _) q.gapGain_pos.le))

def Decayed (a e : ℝ) : Prop :=
  ∀ t, a ≤ e*t → q.gapRadius*Real.exp (-(μ p 1/2)*t) < 1*e

theorem decayed (ha : 0 < a) : ∀ᶠ e in 𝓝[>] (0:ℝ), q.Decayed a e :=
  decay_after_age ha q.rate_pos (add_pos q.block.zpos q.block.ypos).le one_pos

end PreparedModel

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u) (m₀ : CaptureRoom q a r)
include h

theorem four : 3*a/e ≤ 4*a/e := div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le

theorem fourth : 4*a/e ≤ t :=
  (div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le).trans h.left.le

theorem fifth : 5*a/e ≤ t :=
  (div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le).trans h.left.le

theorem late_mem (hs : s ∈ Icc (4*a/e) u) : s ∈ Icc 0 u :=
  Icc_subset_Icc_left (h.positive_start.le.trans h.four) hs

include m₀

theorem gap_initial (hs : s ∈ Icc 0 u) : ‖q.block.gap n (Y s)‖ < q.gapRadius :=
  (norm_sub_le _ _).trans_lt (add_lt_add
    (((wave_fast _).trans (h.amplitude _ hs)).trans_lt m₀.radius.2)
    (q.block.graph_strict n (h.label_mem m₀ hs)))

theorem gap_small (he : q.Decayed a e) (hs : s ∈ Icc (4*a/e) u) :
    ‖q.block.gap n (Y s)‖ ≤ q.gapGain*e := by
  have hh : ∀ j : ℕ, 2*(μ p 1/2) ≤ if j = 0 then μ p 1 else μ p j := by
    intro j
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    split
    · exact le_rfl
    · exact μ_mono _ (by omega)
  have hx := (h.gap_heat m₀).relax q.rate_pos hh
    (h.gap_initial m₀ ⟨h.positive_start.le,h.in_range⟩)
    (mul_nonneg (div_nonneg q.load_nn q.rate_pos.le) h.rate.le) (by
      intro t ht
      rw [← mul_assoc (μ p 1/2),mul_div_cancel₀ _ q.rate_pos.ne']
      exact h.transverse_bound m₀ ht) (Icc_subset_Icc_left h.four hs)
  have hd := he (s-3*a/e) (by
    rw [mul_sub,mul_div_cancel₀ _ h.rate.ne']
    linarith only [(div_le_iff₀ h.rate).mp hs.1])
  unfold PreparedModel.gapGain
  rw [add_mul]
  exact hx.le.trans (add_le_add hd.le le_rfl)

theorem mean_small (he : q.Decayed a e) (hs : s ∈ Icc (4*a/e) u) :
    |meanSpeed p n e Y s - q.block.velocity n
      (par (aMean (Y s)) (tail (Y s).snd),clock p e s)| ≤ q.meanGain*e := by
  have hi := h.late_mem hs
  have hh := h.graph_mean_error m₀ (Icc_subset_Icc_left h.four hs)
  have hz : ‖tail (Y s).snd‖ < q.block.Z := by
    rw [← norm_ext,ext_tail]
    exact ((wave_slow _).trans (h.amplitude _ hi)).trans_lt m₀.radius.2
  rw [← h.clock _ hi,q.block.velocity_eq n (h.mean_range hi).le (h.slow_range hi) hz,bMean,
    vOf_decompose,PreparedModel.meanGain,add_mul,add_mul, mul_assoc (compositionLip _ _ _ _)]
  rw [footCL_apply] at hh
  exact (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.gap_small m₀ he hs)
    (compositionLip_nonneg _ _ _ _)))).trans (le_add_of_nonneg_left (by linarith [h.rate]))

end Flight

end FoldManifolds
