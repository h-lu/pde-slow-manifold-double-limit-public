module
public import Solution.Curvature.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A nonzero endpoint value is detected by a fixed Fourier coefficient
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem peak_power_positive (hL : 0 < p.L) (hf : Continuous φ) (h : 0 < φ (-p.L/2)) :
    ∃ n : ℕ, 0 < integralX p (fun s => φ s * (peakWave p s)^n) := by
  let x := -p.L/2
  let y := p.L/2
  let c := φ x/2
  have hc : 0 < c := half_pos h
  obtain ⟨δ,hδ,hc'⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.eventually (lt_mem_nhds (show c < φ x from half_lt_self h)))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (show x < y by unfold x y; linarith)
    (lt_add_of_pos_right x hδ))
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  have hy := ht'.trans_le (min_le_left _ _)
  have hy' := hs'.trans hy
  have hp := peak_strict hL ⟨hs.le,hy'.le⟩ ⟨ht.le,hy.le⟩ hs'
  have hp' := (peak_nn p t).trans_lt hp
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := x) (b := y)).exists_bound_of_continuousOn
    (f := fun s => c-φ s) (continuous_const.sub hf).continuousOn
  have hi := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (peak_nn p t) hp'.le)
    ((div_lt_one hp').mpr hp)
  obtain ⟨n,hn⟩ := ((hi.const_mul (D*p.L)).eventually (gt_mem_nhds
    (show D*p.L*0 < c*(s-x) by rw [mul_zero]; exact mul_pos hc (sub_pos.mpr hs)))).exists
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hp' _)] at hn
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD x ⟨le_rfl,ht.le.trans hy.le⟩)
  refine ⟨n,?_⟩
  have hf' := ((continuous_const (y := c)).sub hf).mul ((continuous_peak p).pow n)
  have hh : integralX p (fun u => (c-φ u)*peakWave p u^n) ≤
      integralX p (fun _ => D*peakWave p t^n) := by
    refine integralX_mono hL hf'.continuousOn continuousOn_const (fun u hu => ?_)
    rcases le_total t u with ht₀|ht₀
    · exact mul_le_mul ((le_abs_self _).trans (hD u hu))
        (pow_le_pow_left₀ (peak_nn _ _) ((peak_strict hL).antitoneOn ⟨ht.le,hy.le⟩ hu ht₀) _)
        (pow_nonneg (peak_nn _ _) _) hd
    have hl : c < φ u := hc' (show u ∈ ball x δ by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
      change u-x < δ
      linarith [ht'.trans_le (min_le_right _ _)])
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) (pow_nonneg (peak_nn _ _) _)).trans
      (mul_nonneg hd (pow_nonneg (peak_nn _ _) _))
  simp only [sub_mul] at hh
  have hv : ContinuousOn (fun x => peakWave p x^n) (spatial p) := ((continuous_peak p).pow n).continuousOn
  rw [integralX_sub p hL (hv.const_mul _) (hf.continuousOn.fun_mul hv),integralX_const_mul,
    show integralX p (fun _ => D*peakWave p t^n) = p.L*(D*peakWave p t^n) by
      rw [integralX,intervalIntegral.integral_const,smul_eq_mul]; ring] at hh
  have hl := mul_le_mul_of_nonneg_left (peak_power_lower hL ⟨hs,hy'.le⟩ n) hc.le
  unfold x at hn
  linarith only [hl,hn,hh]

theorem detect_endpoint (hL : 0 < p.L) (hf : Continuous φ) (h : φ (-p.L/2) ≠ 0) :
    ∃ k, scalarMode p φ k ≠ 0 := by
  by_contra! hz
  obtain ⟨n,hh⟩ := peak_power_positive hL (hf.const_mul (φ (-p.L/2))) (mul_self_pos.mpr h)
  have hi := vanishing_moments hL hf hz n 0
  simp only [wave_zero,mul_one] at hi
  simp only [mul_assoc,integralX_const_mul,hi,mul_zero,lt_self_iff_false] at hh

end FoldManifolds
