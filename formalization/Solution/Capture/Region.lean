module
public import Solution.Capture.Foot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform region for capture by the graph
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

def remainderRate (r : ℝ) := partialCost p q.l q.b q.C * ((q.block.C+1)*r)

def loadCost := (q.block.C+1)*compositionBound p q.b q.C q.l + 2*q.block.C

theorem graph_nn : 0 ≤ q.block.C := (q.block.graph_jets 0).nn

theorem load_nn : 0 ≤ q.loadCost := by
  have := q.graph_nn
  unfold loadCost compositionBound
  positivity

end PreparedModel

structure CaptureRoom (q : PreparedModel p) (a r : ℝ) : Prop where
  radius : r ∈ Ioo 0 q.block.Z
  region : (q.block.C+1)*r ≤ p.d
  margin : q.block.L + (q.block.C+1)*q.remainderRate r ≤ μ p 1/2
  slow : speedBound p q.l q.b q.C a r ≤ 1

theorem PreparedModel.capture_room (q : PreparedModel p) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CaptureRoom q a r := by
  have hh : ∀ᶠ r in 𝓝 (0:ℝ), q.block.L+(q.block.C+1)*q.remainderRate r ≤ μ p 1/2 :=
    (show Continuous (fun r => q.block.L+(q.block.C+1)*q.remainderRate r) by
      unfold PreparedModel.remainderRate; fun_prop).continuousAt.eventually
        (eventually_le_nhds (by
          simp only [remainderRate,mul_zero,add_zero]
          linarith [q.block.tests.gap,q.block.tests.rate]))
  filter_upwards [Ioo_mem_nhdsGT q.block.zpos,tiny_mul (q.block.C+1) q.domain.scale,
    hh.filter_mono nhdsWithin_le_nhds,((q.domain.speed_limit ha).eventually
      (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds] with r hr hv hm hs using
    ⟨hr,hv.le,hm,hs⟩

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u) (m₀ : CaptureRoom q a r)
include h

theorem mean_range (hs : s ∈ Icc 0 u) : |aMean (Y s)| < q.block.A :=
  (h.trace.size _ hs).trans_lt (z.interior.trans_le q.branch.withinA)

theorem slow_range (hs : s ∈ Icc 0 u) : |bMean (Y s)| ≤ q.block.V :=
  (h.means _ hs).2.2.1.trans q.block.vertical.le

include m₀

theorem label_mem (hs : s ∈ Icc 0 u) :
    footCL (Y s) ∈ slowPatch q.block.V₁ q.block.Z :=
  q.block.foot_label (h.means _ hs).2.2.1
    (((wave_slow _).trans (h.amplitude _ hs)).trans_lt m₀.radius.2)

theorem graph_wave (hs : s ∈ Icc 0 u) :
    waveSize (q.block.foot n (Y s)) ≤ (q.block.C+1)*r :=
  (q.block.foot_wave n (h.label_mem m₀ hs)).trans (mul_le_mul_of_nonneg_left
    ((wave_slow _).trans (h.amplitude _ hs)) (add_nonneg q.graph_nn one_pos.le))

theorem graph_region (hs : s ∈ Icc 0 u) :
    q.block.foot n (Y s) ∈ fieldRegion q.K q.b 0 := by
  obtain ⟨_,ha,hv,_⟩ := h.means _ hs
  apply q.domain.point_region (by simpa using q.domain.entry.le) _ _
    ((h.graph_wave m₀ hs).trans m₀.region)
  · rwa [q.block.foot_mean n (h.label_mem m₀ hs)]
  · rw [bMean,q.block.foot_snd]
    exact hv.trans (by linarith [q.domain.entry])

theorem slow_bound (hs : s ∈ Icc (2*a/e) u) : ‖slowVelocity p n e e Y s‖ ≤ 2*e := by
  have hi := (h.speed_closed q.domain hs).trans (mul_le_of_le_one_right h.rate.le m₀.slow)
  have hl := norm_le_norm_sub_add (slowVelocity p n e e Y s) (flat (-e))
  rw [norm_flat,abs_neg,abs_of_pos h.rate] at hl
  linarith

theorem speed_graph (hs : s ∈ Icc 0 u) :
    q.block.speed n (footCL (Y s)) = composeX p p.R.f 0 (q.block.foot n (Y s)) 0 := by
  rw [composeX,pack_apply (q.domain.field_reg (h.graph_region m₀ hs)).1]
  rfl

theorem graph_mean_error (hs : s ∈ Icc (3*a/e) u) :
    |meanSpeed p n e Y s-q.block.speed n (footCL (Y s))| ≤
      compositionBound p q.b q.C q.l*e + compositionLip p q.b q.C q.l * ‖q.block.gap n (Y s)‖ := by
  have hi := Icc_subset_Icc_left h.positive_start.le hs
  have hh := q.domain.parameter_pair q.domain.budget.scalar.1 ⟨h.rate.le,h.small_e⟩
    (h.region _ hi) (h.graph_region m₀ hi)
  rw [q.block.gap_dist] at hh
  rw [h.actual_mean hs,h.speed_graph m₀ hi]
  exact (coord_le _ 0).trans hh

end Flight

end FoldManifolds

