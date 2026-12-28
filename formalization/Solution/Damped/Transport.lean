module
public import Solution.Damped.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The distinguished coordinates suppress forward growth at observed points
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
variable {O U Λ Q₀ d₀ C₀ : ℝ}

def Cooled (p : Data) (n : ℕ) (e : ℝ) (x : D) : Prop :=
  x.snd ∈ ballN n (2*p.r) ∧ ∃ w ∈ ballN n (2*p.r), ∀ j, J p e ≤ j → keeps n j →
    |high p e x.snd j| ≤ Real.exp (-(e*μ p j*x.fst)/2)*|high p e w j|

theorem full_damping (hL : 0 < p.L) (hB : 1 ≤ p.B) (R : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ j ≥ J p e, R/e ≤ slowRate p e j/2 := by
  have hp := μ_pos p hL (by decide : 0 < 1)
  filter_upwards [self_mem_nhdsWithin,absorb_inverse_power (8*R/μ p 1) 2 hB]
    with e he hJ j hj
  change 0 < e at he
  have hx := (hJ.trans (J_lower p e)).trans (Nat.cast_le.mpr hj)
  rw [Real.rpow_neg he.le,Real.rpow_two] at hx
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (bandWidth_le_rate hL he ((J_pos p e).trans_le hj)) (by norm_num))
  unfold bandWidth
  field_simp at hx ⊢
  linarith only [hx]

theorem Cooled.compensate (hc : Cooled p n e x) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 1) (ht : 1 ≤ x.fst)
    (hr : ∀ j ≥ J p e, barrierExponent p (forceLip p l b C)/e ≤ slowRate p e j/2) :
    bandFactor p e (barrierRate p (forceLip p l b C))*‖activeHigh p n e x‖ ≤ 2*p.r := by
  obtain ⟨hx,w,hw,hd⟩ := hc
  rw [activeHigh_apply,hx.1,← Real.norm_of_nonneg (bandFactor_pos _ _ _).le,← norm_smul]
  refine le_trans (norm_le_of_coords (y := high p e w) ?_) ((norm_high_le p e w).trans hw.2.le)
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (bandFactor_pos _ _ _)]
  by_cases hj : J p e ≤ j ∧ keeps n j
  · refine (mul_le_mul_of_nonneg_left (hd j hj.1 hj.2) (bandFactor_pos _ _ _).le).trans ?_
    rw [← mul_assoc,bandFactor,← Real.exp_add]
    apply mul_le_of_le_one_left (abs_nonneg _)
    have hs := le_mul_of_one_le_right (slowRate_nonneg p he.1.le j) ht
    have hm := (h.barrier_span he.1 he.2 h.lip_nonneg).trans (hr j hj.1)
    unfold slowRate at hs hm
    exact Real.exp_le_one_iff.mpr (by linarith only [hs,hm])
  simp [high_inactive hx hj]

end FoldManifolds

