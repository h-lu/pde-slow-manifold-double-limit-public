module
public import Solution.Mixed.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three bounds for a weighted fluctuation pair
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def StepBall (p : Data) (e : ℝ) (j : ℕ) (L D τ t A : ℝ) (x : E) : Prop :=
  |x.snd j| ≤ A * slowWeight e L τ t ∧
  (∀ k, CloseFast p e j k → |x.fst k| ≤ A * fastWeight p e j L D k t) ∧
  ‖selectRows (farFast p e j) x.fst‖ ≤ A * otherWeight D j ∧
  ‖selectRows (farSlow j) x.snd‖ ≤ A * otherWeight D j

variable {p : Data} {j : ℕ} {e L R H D τ t A B : ℝ} {x : E}

theorem norm_without_selected (p : Data) (e : ℝ) (j : ℕ) (x : E) :
    ‖x - selectedSlow j x‖ ≤ ‖selectRows (CloseFast p e j) x.fst‖ +
      ‖selectRows (farFast p e j) x.fst‖ + ‖selectRows (farSlow j) x.snd‖ := by
  refine (pair_norm_le _).trans (add_le_add ?_ ?_)
  · change ‖x.fst - 0‖ ≤ _
    rw [sub_zero]
    exact (congrArg norm (selectRows_add_compl (CloseFast p e j) x.fst).symm).le.trans
      (norm_add_le _ _)
  · change ‖x.snd - x.snd j • axis j‖ ≤ _
    rw [← selectRows_single,selectRows_compl_sub]; exact le_rfl

theorem norm_selected (j : ℕ) (x : E) : ‖selectedSlow j x‖ = |x.snd j| := by
  rw [selectedSlow,WithLp.prod_norm_eq_of_L2]
  simp [norm_smul,Real.norm_eq_abs,Real.sqrt_sq_eq_abs]

theorem StepBall.mono (h : StepBall p e j L D τ t A x) (hAB : A ≤ B) :
    StepBall p e j L D τ t B x := by
  have ho : 0 ≤ otherWeight D j := by unfold otherWeight; positivity
  have hf (k : ℕ) : 0 ≤ fastWeight p e j L D k t := by
    unfold fastWeight rowDecay expDistance; positivity
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hAB (expDistance_pos _ _ _).le),
    fun k hk => (h.2.1 k hk).trans (mul_le_mul_of_nonneg_right hAB (hf k)),
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hAB ho),
    h.2.2.2.trans (mul_le_mul_of_nonneg_right hAB ho)⟩

theorem StepBall.limit {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 A))
    (h : ∀ n, StepBall p e j L D τ t (a n) x) : StepBall p e j L D τ t A x :=
  ⟨ge_of_tendsto (ha.mul_const _) (Eventually.of_forall fun n => (h n).1),
    fun k hk => ge_of_tendsto (ha.mul_const _) (Eventually.of_forall fun n => (h n).2.1 k hk),
    ge_of_tendsto (ha.mul_const _) (Eventually.of_forall fun n => (h n).2.2.1),
    ge_of_tendsto (ha.mul_const _) (Eventually.of_forall fun n => (h n).2.2.2)⟩

variable (g : StepGate p e j L R H D) (hA : 0 ≤ A) (hτ : τ ∈ stepInterval p e)
  (ht : t ∈ stepInterval p e)
include g hA ht

theorem StepBall.remainder (h : StepBall p e j L D τ t A x) :
    ‖x - selectedSlow j x‖ ≤ A * (3*(D^5 * rowDecay p j)) := by
  have h₁ := (norm_without_selected p e j x).trans (add_le_add
    (add_le_add (selectRows_subsingleton
      (fun _ _ hk hm => CloseFast.unique g.length g.parameter g.row hk hm)
      (mul_nonneg hA (g.weight_other.1.le.trans (g.weight_other.2.trans g.weight_common)))
      (fun k hk => (h.2.1 _ hk).trans (mul_le_mul_of_nonneg_left (g.weight_fast ht k).2 hA)))
      h.2.2.1) h.2.2.2)
  linarith [mul_le_mul_of_nonneg_left (g.weight_other.2.trans g.weight_common) hA]

theorem StepBall.offrow (h : StepBall p e j L D τ t A x) {k : ℕ} (hk : CloseFast p e j k) :
    ‖x - selectedSlow j x‖ ≤ 3*A * fastWeight p e j L D k t := by
  have hp := g.weight_other.1.le.trans (g.other_fast ht k)
  have h₁ : ‖selectRows (CloseFast p e j) x.fst‖ ≤ A * fastWeight p e j L D k t := by
    apply selectRows_subsingleton
      (fun _ _ hu hv => CloseFast.unique g.length g.parameter g.row hu hv) (mul_nonneg hA hp)
    intro m hm
    rw [hm.unique g.length g.parameter g.row hk]
    exact h.2.1 k hk
  have h₂ := (norm_without_selected p e j x).trans (add_le_add
    (add_le_add h₁ h.2.2.1) h.2.2.2)
  linarith [mul_le_mul_of_nonneg_left (g.other_fast ht k) hA]

include hτ

theorem StepBall.norm (h : StepBall p e j L D τ t A x) :
    ‖x‖ ≤ 4*A * slowWeight e L τ t := by
  have hs := norm_le_norm_sub_add x (selectedSlow j x)
  rw [norm_selected] at hs
  linarith [h.1,h.remainder g hA ht,mul_le_mul_of_nonneg_left g.small hA,
    le_mul_of_one_le_right hA (g.weight_slow hτ ht).1]

theorem StepBall.uniform (h : StepBall p e j L D τ t A x) : ‖x‖ ≤ 4*A*H :=
  (h.norm g hA hτ ht).trans (mul_le_mul_of_nonneg_left (g.weight_slow hτ ht).2 (by positivity))

theorem StepGate.ball_of_small (hx : ‖x‖ ≤ A * otherWeight D j) : StepBall p e j L D τ t A x := by
  have h₁ (u : X) (hu : ‖u‖ ≤ ‖x‖) := hu.trans hx
  have hf := h₁ _ (WithLp.norm_fst_le _ x)
  have hs := h₁ _ (WithLp.norm_snd_le _ x)
  refine ⟨(coord_le x.snd j).trans (hs.trans (mul_le_mul_of_nonneg_left
    (g.other_small.trans (g.weight_slow hτ ht).1) hA)),fun k _ => ?_,
    (selectRows_norm _ _).trans hf,(selectRows_norm _ _).trans hs⟩
  exact (coord_le _ _).trans (hf.trans (mul_le_mul_of_nonneg_left (g.other_fast ht k) hA))


end FoldManifolds

