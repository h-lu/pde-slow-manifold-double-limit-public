module
public import Solution.Budgeted.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay away from the time faces with the diagonal tested separately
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
variable {r : ℕ} {L T : ℝ}

namespace BandColumn

theorem edgePart_decay {L R : ℝ} (g : BandGate p e j L R H N)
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

theorem edgeLift_decay {L R : ℝ} (g : BandGate p e j L R H N)
    (ha : 0 ≤ a) (hz : ∀ k, CloseFast p e j k → |(B (last p e)).fst k| ≤ a) (t : ℝ) :
    ‖edgeLift p e j B t‖ ≤ 2*‖B (past p e)‖ +
      (a + 2*pulse (bandWidth p e j) (last p e) t * ‖B (last p e)‖) :=
  (norm_add_le _ _).trans (add_le_add (edgePart_norm _ _ _ _ _ _ _)
    (edgePart_decay g ha hz _ _ _))

theorem edgeInput_source (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (g : BandColumn p l b C M e j H N) (ht : t ∈ stepInterval p e) (f : Frame) (x u : D) (n : ℕ) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (u.fst • tilt p e x.fst j t • readStep n f j x t) (edgeInput p n e f x u j t) := by
  have hs := h.step_source he g.parameter.2 g.row ht
    (show p.h ∈ Icc (-p.h) p.h from ⟨by linarith [g.order],le_rfl⟩) n
    (readPrefix p n e f (j+1) x t) (readPrefix p n e f j x t)
  have hh : readPrefix p n e f (j+1) x t - readPrefix p n e f j x t = readStep n f j x t := by
    rw [readPrefix_succ,Pi.add_apply,add_sub_cancel_left]
  rw [obs_self,obs_self,hh] at hs
  exact (hs.scale (tilt p e x.fst j t)).scale u.fst


theorem edge_input (g : BandColumn p l b C M e j H N) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e) (u : D)
    (hy : TiltBounds p e x.fst j H N d (readStep n f j x)) :
    let z := edgeInput p n e f x u j t
    ‖z‖ ≤ N^2*d*|u.fst| ∧ ∀ k, CloseFast p e j k →
      |z.fst k| ≤ 2*N^7*rowDecay p j*d*|u.fst| := by
  intro z
  let y := u.fst • tilt p e x.fst j t • readStep n f j x t
  have hd := hy.size.1
  have hN := g.pos
  have hr := rowDecay_pos p g.row
  have h₁ : ‖y‖ ≤ N*d*|u.fst| := by
    unfold y
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (tilt_pos _ _ _ _ _).le,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hy.strong _ ht).trans (mul_le_mul_of_nonneg_right g.strong_le hd)) (abs_nonneg _)
  have h₂ : ‖y - selectedSlow j y‖ ≤ N^6*rowDecay p j*d*|u.fst| := by
    unfold y
    rw [selectedSlow_smul,selectedSlow_smul,← smul_sub,← smul_sub,norm_smul,norm_smul,
      Real.norm_of_nonneg (tilt_pos _ _ _ _ _).le,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hy.rest _ ht) (abs_nonneg _)
  have hs : StepSource p e j (forceLip p l b C) (remoteBase p l b C e) y z :=
    edgeInput_source h he g ht f x u n
  constructor
  · exact hs.1.trans ((mul_le_mul g.lip_le h₁ (norm_nonneg _) hN.le).trans_eq (by ring))
  intro k hk
  refine (hs.2.2 k hk).trans ?_
  have hn := mul_le_mul g.lip_le h₂ (norm_nonneg _) hN.le
  have hf := mul_le_mul (mul_le_mul_of_nonneg_right g.remote_le hr.le)
    ((norm_selected_le j y).trans h₁) (norm_nonneg _) (by positivity)
  have hc := g.pow_mono (by positivity : 0 ≤ rowDecay p j*d*|u.fst|) (by decide : 2 ≤ 7)
  linarith only [hn,hf,hc]

theorem jetEdge_bound (g : BandColumn p l b C M e j H N) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (hx : x ∈ wideSet p e) (u : D)
    (hy : TiltBounds p e x.fst j H N d (readStep n f j x)) (t : ℝ) :
    ‖jetEdge p n e f x u j t‖ ≤
      2*((j:ℝ)⁻¹)^2 * (pastCost p l b C e x.fst*|u.fst|) +
        (2*N^7*rowDecay p j*d*|u.fst| +
          2*pulse (bandWidth p e j) (last p e) t * (N^2*d*|u.fst|)) := by
  have hd := hy.size.1
  have hn := g.pos
  have hr := rowDecay_pos p g.row
  have hu := g.edge_input h he (right_mem_Icc.mpr g.span) u hy
  refine (edgeLift_decay g.toBandGate (by positivity) hu.2 t).trans
    (add_le_add ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hu.1
      (mul_nonneg (by norm_num) (pulse_pos _ _ _).le)) _))
  have hh := (edgeInput_total h he (left_mem_Icc.mpr g.span) f x u j n).trans
    (mul_le_mul_of_nonneg_left (pastCost_tilt h he.1 hx.1.1 g.row) (abs_nonneg _))
  linarith only [hh]


end BandColumn

end FoldManifolds

