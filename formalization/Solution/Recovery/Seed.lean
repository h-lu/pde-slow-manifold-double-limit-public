module
public import Solution.Recovery.Backward
public import Solution.Starter.Seeds
public import Solution.Elliptic.Flux
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial frequency from the elliptic equation and slow support
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t H K a : ℝ} {Y F : Path} {y z : E}
variable {δ b C : ℝ} {i : ℕ} {k : Critical} {A : ℝ → ℝ} {v w : W} {f : Frame}

theorem supported_sq_le_mass (hm : n ≤ m) (hn : 0 < n) (hy : P n y.snd = y.snd) :
    ‖y.snd‖^2 ≤ mass m y := by
  rw [← (hasSum_sq y.snd).tsum_eq,tsum_eq_sum (s := Finset.range m)]
  · exact Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (sq_nonneg _)
  · intro j hj
    rw [coord_eq_zero_of_P hn hy (hm.trans (le_of_not_gt (mt Finset.mem_range.mpr hj)))]
    norm_num

def seedLevel (p : Data) (e : ℝ) := e*μ p (J p e - 1) + 1 + (rootFluxLip p)^2

theorem moment_seed_level (he : 0 ≤ e) (hJ : P (J p e) y.snd = y.snd)
    (g : X) (hg : ‖g‖ ≤ rootFluxLip p * ‖y.snd‖)
    (hG : ∀ j, μ p j * y.fst j = g j) (hm : J p e ≤ m) :
    moment p e m y ≤ seedLevel p e * mass m y := by
  have hf (j : ℕ) : μ p j * (y.fst j)^2 ≤ (y.fst j)^2 + (g j)^2 := by
    rw [← hG j]
    nlinarith [sq_nonneg (y.fst j - μ p j * y.fst j),sq_nonneg (μ p j * y.fst j)]
  have hs (j : ℕ) : e*μ p j * (y.snd j)^2 ≤ e*μ p (J p e-1) * (y.snd j)^2 := by
    rcases lt_or_ge j (J p e) with hj|hj
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (μ_mono p (show j ≤ J p e - 1 by omega)) he) (sq_nonneg _)
    · simp [coord_eq_zero_of_P (J_pos p e) hJ hj]
  have hh : ‖g‖^2 ≤ (rootFluxLip p)^2*mass m y := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (supported_sq_le_mass hm (J_pos p e) hJ) (sq_nonneg _)
  unfold seedLevel
  rw [add_mul]
  refine le_trans ?_ (add_le_add le_rfl ((sum_sq_le g (Finset.range m)).trans hh))
  unfold mass moment
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold rowEnergy rowMoment
  linear_combination hf j + hs j + sq_nonneg (y.snd j) +
    mul_nonneg (mul_nonneg he (μ_nonneg p (J p e-1))) (sq_nonneg (y.fst j))

theorem seed_slow (p : Data) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (w v : W) :
    (seed p e A k w - seed p e A k v).snd = ext (w-v) := by
  rw [WithLp.sub_snd,seed,seed,pt_snd,pt_snd]
  exact (extLI.map_sub _ _).symm

theorem RootDomain.seed_level (h : RootDomain p δ) (hg : EntranceData p n k)
    (he : 0 ≤ e) (hw : w ∈ ballN n (2*p.r)) (hv : v ∈ ballN n (2*p.r))
    (h₁ : low p e w = w) (h₂ : low p e v = v) (A : ℝ → ℝ) :
    ∀ᶠ m in atTop, let z := seed p e A k w - seed p e A k v
      moment p e m z ≤ seedLevel p e * mass m z := by
  filter_upwards [eventually_ge_atTop (J p e)] with m hm
  refine moment_seed_level he ?_ (baseFlux p n k w - baseFlux p n k v) ?_ ?_ hm
  · rw [seed_slow,← ext_clip,clip_sub]
    exact congrArg ext (congrArg₂ (·-·) h₁ h₂)
  · have hb := h.flux_lip hg hw.2 hv.2 (s := p.h) ⟨by linarith [h.order],le_rfl⟩
    rwa [lower_self, lower_self, ← seed_slow p e A k] at hb
  · intro j
    rw [WithLp.sub_fst,seed,seed,pt_fst,pt_fst,add_sub_add_right_eq_sub]
    simp only [lp.coeFn_sub, Pi.sub_apply, mul_sub, ← hg.flux hw.2, ← hg.flux hv.2,
      baseLift,baseField, Function.comp_apply,hw.1,hv.1]

end FoldManifolds
