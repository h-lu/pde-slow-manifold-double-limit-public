module
public import Solution.CenterAge.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform estimate with the exact first-mode linear coefficient
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b α t T R η δ C e : ℝ} {z w : W}
  {n m : ℕ} {S : Family}

theorem SectionGraph.retained_estimate (h : SectionGraph p Y n d k)
    (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hf : p.R.f = (quadratic 2).f)
    (hz : z ∈ ballN n d.Z) (hu : ‖z‖ ≤ 1) :
    let u := surface k (k.af z) (vOf (bf k z) z)
    ‖lower p 0 u‖ ≤ firstWeight p * ‖z‖ + foldCost p d * ‖z‖^2 := by
  let v := vOf (bf k z) z
  let u := surface k (k.af z) v
  have hw := firstWeight_pos p
  have hc := productScale_nonneg p
  have hC := h.2.1
  obtain ⟨hm,he,hab,ha,hb⟩ := h.retained_fold hz
  have ha₀ : |u 0| ≤ d.C*‖z‖^2 := by rw [hm]; linarith [abs_nonneg (bf k z)]
  have h₁ : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hC.le
  have hu' : ‖u‖ ≤ 2*d.C*‖z‖ := by
    change ‖u‖ ≤ _ at ha
    rw [hm] at ha₀
    linarith
  have hv' : ‖v‖ ≤ (d.C+1)*‖z‖ := by
    change ‖v‖ ≤ _ at hb
    linarith [abs_nonneg (k.af z)]
  have hq := quadratic_retained_bound p hh (hπ.symm ▸ Real.pi_pos) hπ hf he
  rw [Q_vOf,norm_ext] at hq
  have hb' : ‖u‖ ≤ ‖z‖ + (d.C + productScale p*(2*d.C)^2 +
      2*(productScale p*(d.C+1)^2))*‖z‖^2 := by
    have ht : ‖u‖ ≤ |u 0| + ‖z‖ + productScale p*‖u‖^2 + 2*(productScale p*‖v‖^2) := hq
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu' 2) hc,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' 2) hc]
  have ht : ‖lower p 0 u‖ ≤ |u 0| + firstWeight p * ‖u‖ := lower_norm_mean p (by linarith) u
  change ‖lower p 0 u‖ ≤ _
  unfold foldCost
  linarith [mul_le_mul_of_nonneg_left hb' hw.le]


theorem retained_first (p : Data) (hh : 1/2 < p.h) (z : W) (b : ℝ) :
    firstWeight p * |z 0| ≤ ‖lower p 0 (vOf b z)‖ := by
  have he := coord_le (lower p 0 (vOf b z)) 1
  rw [lower_coord p (show 0 ≤ p.h by linarith),abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (q_pos p 1) _)] at he
  simpa [vOf,firstWeight] using he

end FoldManifolds

