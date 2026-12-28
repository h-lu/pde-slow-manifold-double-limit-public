module
public import Solution.Comparison.Project
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two scales for the omitted frequencies of an individual step
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

theorem restrictPair_idem (n : ℕ) (x : E) : restrictPair n (restrictPair n x) = restrictPair n x :=
  pt_ext (P_idem n x.fst) (P_idem n x.snd)

theorem omitted_pair_tail (hi : i ≤ p.h) (n : ℕ) (x : E) :
    ‖obs p i (x-restrictPair n x)‖ ≤ (q p n)^((i-p.h)/2)*‖x-restrictPair n x‖ := by
  simpa only [map_sub,restrictPair_idem,sub_self,sub_zero] using
    omitted_pair hi n (x-restrictPair n x)

theorem tailRows (n : ℕ) (x : X) : x-P n x = selectRows (fun k => ¬keeps n k) x := by
  exact eq_of_coords fun k => by by_cases h : keeps n k <;>
    simp [P_apply,selectRows_apply,h]

theorem mixedInverse_omitted (he : e ∈ Ioc 0 1) (hj : j < n)
    (hg : 0 < slowGap p e j n) (hc : Continuous F)
    (hb : ∀ r ∈ stepInterval p e, ‖F r‖ ≤ U) (ht : t ∈ stepInterval p e) (τ x : ℝ) :
    let y := mixedInverse p e τ j x F t
    ‖y - restrictPair n y‖ ≤ 4 * (U / slowGap p e j n) := by
  let S := fun k => ¬keeps n k
  have hs (k : ℕ) (hk : S k) : slowRate p e n ≤ slowRate p e k :=
    slowRate_mono p he.1.le (le_of_not_gt fun h => hk (Or.inr h))
  intro y
  have h₁ : ‖selectRows S y.fst‖ ≤ 2 * (U / slowGap p e j n) := by
    apply green_gap (d := fastGap p e j) hg _ ht (fastCL.continuous.comp hc)
      (fun _ hr => (WithLp.norm_fst_le _ _).trans (hb _ hr))
    intro k hk
    exact (sub_le_sub_right ((hs k hk).trans (mul_le_of_le_one_left
      (μ_nonneg p k) he.2)) _).trans (le_abs_self _)
  have h₂ : selectRows S y.snd =
      selectRows S (green (slowGap p e j) (past p e) (last p e) (slowCL ∘ F) t) := by
    refine eq_of_coords fun k => ?_
    rw [selectRows_apply,selectRows_apply]
    split
    next hk =>
      have hkj : k ≠ j := fun h => hk (show keeps n k from .inr (h ▸ hj))
      unfold y mixedInverse
      rw [linearMixed_slow _ _ _ _ _ ht hc,ite_eq_right hkj,
        green_apply _ ht (slowCL.continuous.comp hc)]
      rfl
    next => rfl
  have h₃ : ‖selectRows S y.snd‖ ≤ 2 * (U / slowGap p e j n) := by
    rw [h₂]
    exact green_gap hg (fun k hk => (sub_le_sub_right (hs k hk) _).trans (le_abs_self _))
      ht (slowCL.continuous.comp hc) (fun _ hr => (WithLp.norm_snd_le _ _).trans (hb _ hr))
  refine (pair_norm_le _).trans ?_
  rw [fast_sub,slow_sub,restrictPair_apply,pt_fst,pt_snd,tailRows,tailRows]
  exact (add_le_add h₁ h₃).trans_eq (by ring)

theorem slowGap_positive (hL : 0 < p.L) (he : 0 < e) (hj : j < n) :
    0 < slowGap p e j n := by
  have hs := slowGap_separated (p := p) hL he hj.ne
  have hv := slowRate_mono p he.le hj.le
  rw [slowGap,abs_of_nonpos (sub_nonpos.mpr hv)] at hs
  exact (bandWidth_pos hL he (Nat.zero_le j |>.trans_lt hj)).trans_le (hs.trans_eq
    (neg_sub _ _))

theorem slowGap_generic (p : Data) (he : 0 ≤ e) (hj : j < n) :
    e*μ p n ≤ (n:ℝ)*slowGap p e j n := by
  have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have h₀ : (n:ℝ)^2 ≤ n*((n:ℝ)^2-(j:ℝ)^2) := by
    have h₁ : (n:ℝ) ≤ (n:ℝ)^2-(j:ℝ)^2 := by
      nlinarith [show (0:ℝ) ≤ j by positivity]
    exact (sq _).le.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [slowGap,slowRate_diff,μ_eq_mul_sq p n]
  linarith only [mul_le_mul_of_nonneg_left h₀ (mul_nonneg he (μ_nonneg p 1))]

theorem slowGap_supported (p : Data) (he : 0 ≤ e) (hj : 2*j ≤ n) :
    e*μ p n ≤ 2*slowGap p e j n := by
  have hj' : 2*(j:ℝ) ≤ n := by exact_mod_cast hj
  have h₀ : (n:ℝ)^2 ≤ 2*((n:ℝ)^2-(j:ℝ)^2) := by
    nlinarith [pow_le_pow_left₀ (by positivity) hj' 2]
  rw [slowGap,slowRate_diff,μ_eq_mul_sq p n]
  linarith only [mul_le_mul_of_nonneg_left h₀ (mul_nonneg he (μ_nonneg p 1))]


def omittedCost (p : Data) (l : ℕ) (b C e H : ℝ) :=
  4*(forceLip p l b C*(8*H))*(inverseScale p/e)

theorem omitted_scale (hL : 0 < p.L) (he : 0 < e) (hj : j < n) (hi : i ∈ Icc (-p.h) p.h)
    (hU : 0 ≤ U) (hgap : e*μ p n ≤ U*slowGap p e j n) :
    (q p n)^((i-p.h)/2) / slowGap p e j n ≤
      inverseScale p/e * ((n:ℝ)^(i-p.h-2)*U) := by
  have hn := Nat.zero_le j |>.trans_lt hj
  have h₀ := μ_pos p hL hn
  have hg := slowGap_positive hL he hj
  have hq := Real.rpow_pos_of_pos (q_pos p n) ((i-p.h)/2)
  calc
    _ ≤ ((q p n)^((i-p.h)/2) / μ p n)*(U/e) := by
      field_simp
      linarith only [hgap]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (two_orders_scale hL hi hn)
      (div_nonneg hU he.le)).trans_eq (by ring)

theorem Mixed.omitted (hy : Mixed p m e τ j a Z Y) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) (hτ : τ ∈ stepInterval p e)
    (hz : ContinuousOn Z (stepInterval p e))
    (hv : TiltBounds p e τ j H D |a| Y) (hH : 0 ≤ H)
    (hj : j < n) (hi : i ∈ Icc (-p.h) p.h) (hU : 0 ≤ U)
    (hgap : e*μ p n ≤ U*slowGap p e j n) (ht : t ∈ stepInterval p e) :
    ‖obs p i (tilt p e τ j t • (Y t - restrictPair n (Y t)))‖ ≤
      omittedCost p l b C e H * ((n:ℝ)^(i-p.h-2)*U) * |a| := by
  obtain ⟨F,hF,hf,hw⟩ := hy.formula h he hτ hz
  have hB (r) (hr : r ∈ stepInterval p e) : ‖F r‖ ≤ forceLip p l b C*(8*H*|a|) := by
    rw [hw _ hr,norm_smul,Real.norm_of_nonneg (tilt_pos _ _ _ _ _).le]
    have hc := h.strong he hr m (Z r+Y r) (Z r)
    rw [add_sub_cancel_left] at hc
    refine (mul_le_mul_of_nonneg_left hc (tilt_pos _ _ _ _ _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.strong _ hr) h.lip_nonneg
  have hg := slowGap_positive h.length he.1 hj
  have h₀ := mixedInverse_omitted ⟨he.1,he'⟩ hj hg hF hB ht τ a
  have hq := Real.rpow_pos_of_pos (q_pos p n) ((i-p.h)/2)
  rw [smul_sub,← map_smul]
  change ‖obs p i (tilting p e τ j Y t - restrictPair n (tilting p e τ j Y t))‖ ≤ _
  rw [hf ht]
  refine (omitted_pair_tail hi.2 _ _).trans ((mul_le_mul_of_nonneg_left h₀ hq.le).trans ?_)
  have := h.lip_nonneg
  unfold omittedCost
  have hm := mul_le_mul_of_nonneg_left (omitted_scale h.length he.1 hj hi hU hgap)
    (by positivity : 0 ≤ 4*(forceLip p l b C*(8*H))*|a|)
  exact le_trans (le_of_eq (by ring)) (le_trans hm (le_of_eq (by ring)))


end FoldManifolds
