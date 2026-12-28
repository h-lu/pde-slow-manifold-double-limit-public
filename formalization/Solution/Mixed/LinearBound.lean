module
public import Solution.Mixed.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A factor of one half for the homogeneous part of the mixed operator
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j : ℕ} {e L R H D τ t A : ℝ} {X₀ F : Path}

def mixedInverse (p : Data) (e τ : ℝ) (j : ℕ) (x : ℝ) (F : Path) :=
  linearMixed p e (past p e) (last p e) τ j x F

theorem StepGate.linear_bound (g : StepGate p e j L R H D)
    (hA : 0 ≤ A) (hτ : τ ∈ stepInterval p e) (hc : Continuous F)
    (hx : ∀ t ∈ stepInterval p e, StepBall p e j L D τ t A (X₀ t))
    (hf : ∀ t ∈ stepInterval p e, StepSource p e j L R (X₀ t) (F t))
    (z : ℝ) (ht : t ∈ stepInterval p e) :
    StepBall p e j L D τ t (A/2 + |z|) (mixedInverse p e τ j z F t) := by
  have hb (r : ℝ) (hr : r ∈ stepInterval p e) : ‖F r‖ ≤ L*(4*A*H) :=
    (hf r hr).total g hA hτ hr (hx _ hr)
  have ha : 0 ≤ A/2 := by positivity
  have ha' : A/2 ≤ A/2 + |z| := le_add_of_nonneg_right (abs_nonneg _)
  have h₀ := (g.far_cost hA).trans (mul_le_mul_of_nonneg_right ha' g.weight_other.1.le)
  unfold mixedInverse
  refine ⟨?_,?_,?_,?_⟩
  · rw [linearMixed_at p e τ j z ht hc]
    have hi := uIcc_subset_Icc hτ ht
    have hu := response_bound (f := fun r => (F r).snd j) (k := 0) (by rw [zero_mul]) ha
      (fun r hr => (hf _ (hi hr)).distinguished g hA hτ (hi hr) (hx _ (hi hr))) z
    rw [add_mul,add_comm]
    exact hu.trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) (g.weight_slow hτ ht).1) le_rfl)
  · intro k hk
    rw [linearMixed_fast p e τ j z ht hc]
    have hi := uIcc_subset_Icc (edge_mem g.span (fastGap p e j k)) ht
    have hu := response_bound (f := fun r => (F r).fst k) (edge_direction ht (fastGap p e j k))
      (mul_nonneg ha (mul_nonneg (by positivity) (rowDecay_pos p g.row).le))
      (fun r hr => (hf _ (hi hr)).exceptional g hA hτ (hi hr) (hx _ (hi hr)) hk) 0
    rw [abs_zero,zero_add,mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right ha' (g.weight_other.1.le.trans (g.other_fast ht k)))
  · refine le_trans ?_ h₀
    exact green_gap (d := fastGap p e j) (R := farFast p e j) g.gap
      (fun k hk => le_of_not_gt hk) ht (fastCL.continuous.comp hc)
      (fun r hr => (WithLp.norm_fst_le _ _).trans (hb r hr))
  · rw [linearMixed_far_slow]
    refine le_trans ?_ h₀
    exact green_gap g.gap (fun _ hk => slowGap_separated g.length g.ep hk)
      ht (slowCL.continuous.comp hc) (fun r hr => (WithLp.norm_snd_le _ _).trans (hb r hr))


end FoldManifolds

