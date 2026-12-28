module
public import Solution.Singular.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# At equal mean, the clock identifies the phase through the outgoing segment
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
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

def PreparedModel.phasePrice (q : PreparedModel p) (A c : ℝ) :=
  2*q.timePrice c+q.slowPrice A c

def PreparedModel.pairPrice (q : PreparedModel p) (A c : ℝ) :=
  q.gapGain+(q.block.C+1)*(q.slowPrice A c+2*q.phasePrice A c)

structure SingularState (q : PreparedModel p) (n : ℕ) (Z : Path) (θ : ℝ) (w : E) : Prop where
  slow : w.snd = (Z θ).snd
  graph : q.block.foot n w = w
  clock : q.branch.clipped n (aMean w) (labelPath Z θ) = p.b-θ

namespace CoupledRun
variable (m₀ : CoupledRun z a r D₀ ι R c A e n w₀ Y Z t u T)
include m₀

theorem after_three (hs : s ∈ Icc (5*a/e) u) : s ∈ Icc (3*a/e) u :=
  Icc_subset_Icc_left m₀.flight.four (m₀.flight.mid hs)

theorem after_two (hθ : θ ∈ Icc (5*a) T) : θ ∈ Icc (2*a) T :=
  Icc_subset_Icc_left (by linarith [m₀.age]) hθ

theorem lag_wave (hs : s ∈ Icc (5*a/e) u) (hθ : θ ∈ Icc (5*a) T) :
    ‖labelPath Y s-labelPath Z θ‖ ≤ q.slowPrice A c*delay p e+|e*s-θ| := by
  rcases le_total (e*s) θ with hl|hl
  · have ht := hl.trans hθ.2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (labelPath Z (e*s)) _).trans
      (add_le_add ((labelPath_slow _ _ _ _).trans (m₀.lag hs ht))
        (m₀.branch.speed _ (m₀.after_two hθ) _ (m₀.after_two (age_retime m₀.step ht
          (right_mem_Icc.mpr hs.1)))))
  have ht : θ/e ∈ Icc (5*a/e) u := ⟨div_le_div_of_nonneg_right hθ.1 m₀.step.le,
    (div_le_iff₀ m₀.step).mpr (by linarith [mul_le_mul_of_nonneg_left hs.2 m₀.step.le])⟩
  have ht' := m₀.lag ht (by rw [mul_div_cancel₀ _ m₀.step.ne']; exact hθ.2)
  rw [mul_div_cancel₀ _ m₀.step.ne'] at ht'
  have hi := (m₀.flight.fit m₀.sweep m₀.room m₀.time hs).motion _
    (right_mem_Icc.mpr hs.1) _ ⟨ht.1,(div_le_iff₀ m₀.step).mpr (by linarith)⟩
  rw [← abs_of_pos m₀.step,← abs_mul,abs_of_pos m₀.step,mul_sub,mul_div_cancel₀ _ m₀.step.ne'] at hi
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (labelPath Y (θ/e)) _).trans
    (add_le_add hi ((labelPath_slow _ _ _ _).trans ht'))

theorem lag_slow (hs : s ∈ Icc (5*a/e) u) (hθ : θ ∈ Icc (5*a) T) :
    ‖(Y s).snd-(Z θ).snd‖ ≤ q.slowPrice A c*delay p e+2*|e*s-θ| := by
  rcases le_total (e*s) θ with hl|hl
  · have ht := hl.trans hθ.2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Z (e*s)).snd _).trans
      (add_le_add (m₀.lag hs ht)
        (m₀.branch.slow_lip (m₀.after_two hθ) (m₀.after_two (age_retime m₀.step ht
          (right_mem_Icc.mpr hs.1)))))
  have ht : θ/e ∈ Icc (5*a/e) u := ⟨div_le_div_of_nonneg_right hθ.1 m₀.step.le,
    (div_le_iff₀ m₀.step).mpr (by linarith [mul_le_mul_of_nonneg_left hs.2 m₀.step.le])⟩
  have ht' := m₀.lag ht (by rw [mul_div_cancel₀ _ m₀.step.ne']; exact hθ.2)
  rw [mul_div_cancel₀ _ m₀.step.ne'] at ht'
  have hi := m₀.flight.slow_band m₀.sweep.slow (m₀.after_three ht) (m₀.after_three hs)
  rw [mul_sub,mul_div_cancel₀ _ m₀.step.ne'] at hi
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Y (θ/e)).snd _).trans (add_le_add hi ht')

theorem phase (hs : s ∈ Icc (5*a/e) u) (hθ : θ ∈ Icc (5*a) T)
    (hw : SingularState q n Z θ w) (ha : aMean (Y s) = aMean w) :
    |e*s-θ| ≤ q.phasePrice A c*delay p e := by
  have hf := m₀.flight.fit m₀.sweep m₀.room m₀.time hs
  have hs' := right_mem_Icc.mpr hs.1
  have h₁ := hf.bound _ hs'
  have h₂ := hf.label _ hs'
  have h₃ := m₀.branch.label _ (m₀.branch.later (m₀.after_two hθ))
  have hl := q.branch.clipped_compare n h₁ h₁ le_rfl hf.radius.2 h₂ h₃
  have hr := q.branch.clipped_compare n h₁ h₁ le_rfl hf.radius.2 h₃ h₂
  rw [norm_sub_rev] at hr
  have hb := (abs_le.mp (hf.close _ hs'))
  have he := hw.clock
  rw [← ha] at he
  rw [he] at hl hr
  have hh := mul_le_mul hf.small (m₀.lag_wave hs hθ) (norm_nonneg _) (by norm_num)
  unfold clock at hb
  unfold PreparedModel.phasePrice
  rcases le_total θ (e*s) with hi|hi
  · rw [abs_of_nonneg (sub_nonneg.mpr hi)] at hh ⊢
    linarith only [hr,hh,hb.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr hi)] at hh ⊢
    linarith only [hl,hh,hb.1]

theorem paired (hs : s ∈ Icc (5*a/e) u) (hθ : θ ∈ Icc (5*a) T)
    (hw : SingularState q n Z θ w) (ha : aMean (Y s) = aMean w) :
    ‖Y s-w‖ ≤ q.pairPrice A c*delay p e := by
  have hx : footCL w ∈ slowPatch q.block.V₁ q.block.Z := by
    have hh := m₀.branch.label_mem (m₀.branch.later (m₀.after_two hθ))
    rw [footCL_apply] at hh ⊢
    rw [hw.slow]
    exact hh
  have hi := m₀.gap_bound (m₀.flight.mid hs) hx hw.graph
  rw [ha,sub_self,abs_zero,zero_add,hw.slow] at hi
  have hb := (m₀.lag_slow hs hθ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (m₀.phase hs hθ hw ha) (by norm_num)))
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left m₀.flight.linear_delay q.gapGain_pos.le)
    (mul_le_mul_of_nonneg_left hb (add_nonneg q.graph_nn one_pos.le))).trans_eq ?_)
  unfold PreparedModel.pairPrice
  ring

end CoupledRun

end FoldManifolds
