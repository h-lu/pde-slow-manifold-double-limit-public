module
public import Solution.Boundary.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size of the inhomogeneous boundary data in strong and exceptional rows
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

theorem edgeInput_total (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ stepInterval p e) (f : Frame) (x u : D) (j n : ℕ) :
    ‖edgeInput p n e f x u j t‖ ≤ |u.fst| * (tilt p e x.fst j t * (2*forceBound p l b C)) := by
  rw [edgeInput,Pi.smul_apply,tilting,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_of_nonneg (tilt_pos _ _ _ _ _).le,Pi.sub_apply,two_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (h.norm he ht n _) (h.norm he ht n _)))
    (tilt_pos _ _ _ _ _).le) (abs_nonneg _)

theorem edgeInput_source (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (g : ColumnGate p l b C M e j H N) (ht : t ∈ stepInterval p e) (f : Frame) (x u : D) (n : ℕ) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (u.fst • tilt p e x.fst j t • readStep n f j x t) (edgeInput p n e f x u j t) := by
  have hs := h.step_source he g.parameter.2 g.row ht
    (show p.h ∈ Icc (-p.h) p.h from ⟨by linarith [g.order],le_rfl⟩) n
    (readPrefix p n e f (j+1) x t) (readPrefix p n e f j x t)
  have hh : readPrefix p n e f (j+1) x t - readPrefix p n e f j x t = readStep n f j x t := by
    rw [readPrefix_succ,Pi.add_apply,add_sub_cancel_left]
  rw [obs_self,obs_self,hh] at hs
  exact (hs.scale (tilt p e x.fst j t)).scale u.fst


theorem ColumnGate.edge_input (g : ColumnGate p l b C M e j H N) (h : CutDomain p l K b C)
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
  have hc := g.pow (by positivity : 0 ≤ rowDecay p j*d*|u.fst|) (by decide : 2 ≤ 7)
  linarith only [hn,hf,hc]

def pastCost (p : Data) (l : ℕ) (b C e τ : ℝ) :=
  (2*forceBound p l b C) / (e * μ p 1 * (τ-past p e))

theorem pastCost_nonneg (h : CutDomain p l K b C) (he : 0 < e) (hτ : past p e < τ) :
    0 ≤ pastCost p l b C e τ := by
  have := μ_nonneg p 1
  have := sub_pos.mpr hτ
  have := h.entry
  unfold pastCost forceBound compositionBound
  positivity

theorem pastCost_tilt (h : CutDomain p l K b C) (he : 0 < e) (hτ : past p e < τ)
    (hj : 0 < j) :
    tilt p e τ j (past p e) * (2*forceBound p l b C) ≤
      ((j:ℝ)⁻¹)^2 * pastCost p l b C e τ := by
  have hμ := μ_pos p h.length (by decide : 0 < 1)
  have ht := sub_pos.mpr hτ
  have := h.entry
  have ha : 0 ≤ 2*forceBound p l b C := by unfold forceBound compositionBound; positivity
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  let a := e*μ p j*(τ-past p e)
  have hm := μ_pos p h.length hj
  have hh : 0 < a := by unfold a; positivity
  have hi : tilt p e τ j (past p e) ≤ a⁻¹ := by
    rw [tilt,slowRate,show e * μ p j * (past p e - τ) = -a by unfold a; ring,Real.exp_neg]
    exact inv_anti₀ hh (by linarith [Real.add_one_le_exp a])
  refine (mul_le_mul_of_nonneg_right hi ha).trans_eq ?_
  unfold a pastCost
  rw [μ_eq_mul_sq p j]
  field_simp

theorem jetEdge_bound (g : ColumnGate p l b C M e j H N) (h : CutDomain p l K b C)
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
  refine (edgeLift_decay g.toStepGate (by positivity) hu.2 t).trans
    (add_le_add ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hu.1
      (mul_nonneg (by norm_num) (pulse_pos _ _ _).le)) _))
  have hh := (edgeInput_total h he (left_mem_Icc.mpr g.span) f x u j n).trans
    (mul_le_mul_of_nonneg_left (pastCost_tilt h he.1 hx.1.1 g.row) (abs_nonneg _))
  linarith only [hh]


end FoldManifolds
