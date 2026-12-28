module
public import Solution.Boundary.Representation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay of the homogeneous terms away from the terminal faces
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}

theorem norm_directed_le (d : ℕ → ℝ) (S : ℕ → Prop) (r : ℝ) (z : X) :
    ‖directed d S r z‖ ≤ ‖z‖ :=
  (diagonal_norm_le (directedFactor_le d S r) z).trans_eq (one_mul _)

theorem edgePart_norm (p : Data) (e : ℝ) (j : ℕ) (σ : ℝ → Prop) (s : ℝ) (z : E) (t : ℝ) :
    ‖edgePart p e j σ s z t‖ ≤ 2*‖z‖ := by
  rw [edgePart,two_mul]
  exact (norm_pt_le _ _).trans (add_le_add
    ((norm_directed_le _ _ _ _).trans (WithLp.norm_fst_le _ _))
    ((norm_directed_le _ _ _ _).trans (WithLp.norm_snd_le _ _)))

theorem edgePart_decay {L R : ℝ} (g : StepGate p e j L R H N)
    {z : E} (ha : 0 ≤ a) (hz : ∀ k, CloseFast p e j k → |z.fst k| ≤ a)
    (σ : ℝ → Prop) (s t : ℝ) :
    ‖edgePart p e j σ s z t‖ ≤ a + 2*pulse (bandWidth p e j) s t * ‖z‖ := by
  let y := edgePart p e j σ s z t
  let S := CloseFast p e j
  let r := pulse (bandWidth p e j) s t
  have hr : 0 ≤ r := (pulse_pos _ _ _).le
  have h₁ : ‖selectRows S y.fst‖ ≤ a := by
    refine selectRows_subsingleton (fun _ _ => CloseFast.unique g.length g.parameter g.row) ha ?_
    intro k hk
    unfold y
    rw [edgePart_fst]
    split
    · rw [abs_mul,abs_of_pos (pulse_pos _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pulse_le (abs_nonneg _) _ _)).trans (hz k hk)
    rw [abs_zero]; exact ha
  have h₂ : ‖selectRows (fun k => ¬S k) y.fst‖ ≤ r*‖z‖ :=
    (directed_gap (d := fastGap p e j) (a := bandWidth p e j) (R := fun k => ¬S k)
      (fun _ hk => le_of_not_gt hk) (fun k => σ (fastGap p e j k)) (t-s) z.fst).trans
        (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ _) hr)
  have h₃ : ‖y.snd‖ ≤ r*‖z‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ _) hr)
    refine norm_le_of_coords_mul hr fun k => ?_
    unfold y
    rw [edgePart_snd]
    split
    next hk =>
      rw [abs_mul,abs_of_pos (pulse_pos _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (slowGap_separated g.length g.ep hk.1)) (abs_nonneg _))) (abs_nonneg _)
    rw [abs_zero]; exact mul_nonneg hr (abs_nonneg _)
  have hf : ‖y.fst‖ ≤ a + r*‖z‖ := by
    simpa only [selectRows_add_compl] using (norm_add_le _ _).trans (add_le_add h₁ h₂)
  refine (norm_pt_le y.fst y.snd).trans ((add_le_add hf h₃).trans_eq ?_)
  unfold r; ring

theorem edgeLift_decay {L R : ℝ} (g : StepGate p e j L R H N)
    (ha : 0 ≤ a) (hz : ∀ k, CloseFast p e j k → |(B (last p e)).fst k| ≤ a) (t : ℝ) :
    ‖edgeLift p e j B t‖ ≤ 2*‖B (past p e)‖ +
      (a + 2*pulse (bandWidth p e j) (last p e) t * ‖B (last p e)‖) :=
  (norm_add_le _ _).trans (add_le_add (edgePart_norm _ _ _ _ _ _ _)
    (edgePart_decay g ha hz _ _ _))

end FoldManifolds
