module
public import Solution.Pairs.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A simultaneous barrier for growing and decaying forced rows
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}


theorem ForcedRow.barrier (g : ForcedRow W₀ e L τ T φ ψ φ' ψ') (h : WaveCap W₀ τ T C)
    (he : e ∈ Icc 0 1) (hL : 0 ≤ L)
    (hR : 4*C+3-2*e*L ≤ 2*R) (hφ : |φ τ| ≤ B) (hψ : ψ τ = 0)
    (hf : ∀ t ∈ Icc τ T, |φ' t| ≤ B*Real.exp (R*(t-τ)))
    (hg : ∀ t ∈ Icc τ T, |ψ' t| ≤ B*Real.exp (R*(t-τ)))
    (ht : t ∈ Icc τ T) : |φ t|+|ψ t| ≤ 2*B*Real.exp (R*(t-τ)) := by
  let U := fun t => B*Real.exp (R*(t-τ))
  have hb := (abs_nonneg _).trans hφ
  have hd (s : ℝ) : HasDerivAt U (R*U s) s := by
    unfold U
    convert ((((hasDerivAt_id' s).sub_const τ).const_mul R).exp.const_mul B) using 1
    ring
  have hh : φ t^2+ψ t^2-U t^2 ≤ 0 := by
    have hc : ContinuousOn U (Icc τ T) := fun _ _ => (hd _).continuousAt.continuousWithinAt
    have h₀ : φ τ^2+ψ τ^2-U τ^2 ≤ 0 := by
      simp only [U,sub_self,mul_zero,Real.exp_zero,mul_one,hψ,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,add_zero,sub_nonpos]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hφ 2
    refine (gronwall_of_deriv (k := 4*C+1-2*e*L) (x := fun t => φ t^2+ψ t^2-U t^2)
      (((g.fst.pow 2).add (g.snd.pow 2)).sub (hc.pow 2)) ?_ ht).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h₀)
    intro s hs
    obtain ⟨d,hd',hde⟩ := g.energy h he hL hs
    have hU : HasDerivAt (fun t => U t^2) (2*R*U s^2) s := by
      convert (hd s).mul (hd s) using 1
      · ext; simp [sq]
      ring
    have hi {y : ℝ} (hy : |y| ≤ U s) : y^2 ≤ U s^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    refine ⟨_,?_,hde.sub hU⟩
    linarith only [hi (hf s (Ioo_subset_Icc_self hs)),
      hi (hg s (Ioo_subset_Icc_self hs)),hd',
      mul_le_mul_of_nonneg_right hR (sq_nonneg (U s))]
  have hu : 0 ≤ U t := mul_nonneg hb (Real.exp_pos _).le
  have hf' : |φ t| ≤ U t := by nlinarith only [hu,hh,sq_abs (φ t),sq_nonneg (ψ t)]
  have hg' : |ψ t| ≤ U t := by nlinarith only [hu,hh,sq_abs (ψ t),sq_nonneg (φ t)]
  rw [mul_assoc,two_mul]
  exact add_le_add hf' hg'

def mixedSeedCap (p : Data) (H : ℝ) := inverseRow p 0 * (H*(rootLip p+1)*(rootLip p+1))
def mixedForceCap (p : Data) (C D₀ : ℝ) :=
  productScale p*((formCost p C D₀+1)*(D₀+1))
def mixedCap (p : Data) (C D₀ H : ℝ) := mixedSeedCap p H + mixedForceCap p C D₀

namespace WavePair
variable (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
include g

theorem seed_cap : 0 ≤ mixedSeedCap p H := by
  have hx := g.domain.sections.inverse_pos 0
  have hy := g.cubic.big
  unfold mixedSeedCap
  rw [mul_assoc H,← sq]; positivity

theorem force_cap : 0 ≤ mixedForceCap p C D₀ := by
  have := g.cubic.budget4.scalar.1.1
  have := g.form_nn g.cubic.budget4.scalar.1.1
  have := productScale_nonneg p
  unfold mixedForceCap; positivity

theorem mixed_nn : 0 ≤ mixedCap p C D₀ H := add_nonneg g.seed_cap g.force_cap

theorem fast_start (m : ℕ) : |(Y τ).fst m| ≤ mixedCap p C D₀ H := by
  have hx := g.stable.pair_region g.data g.cubic.toForceJets g.stable.null_ball
    (by rw [norm_zero,mul_zero]; exact g.cubic.scale.le)
  rw [pairLift_zero g.data] at hx
  have hy (i : ℕ) : ‖fderiv ℝ (pairLift p n k) 0 (modeLabel i)‖ ≤ rootLip p+1 := by
    simpa only [modeLabel_norm,mul_one] using g.stable.pair_norm g.data g.stable.null_ball (modeLabel i)
  have ha := (norm_nonneg _).trans (hy i)
  rw [g.mixed.seed,pairStart,pt_fst,rootQuadratic]
  refine (coord_le _ _).trans ((g.domain.sections.inverse_norm _ _).trans
    (le_trans ?_ (le_add_of_nonneg_right g.force_cap)))
  exact mul_le_mul_of_nonneg_left ((g.cubic.second_bound g.cubic.budget4.scalar.1 hx _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hy i) g.cubic.big.le) (hy j)
      (norm_nonneg _) (mul_nonneg g.cubic.big.le ha))) (g.domain.sections.inverse_pos _).le

end WavePair

end FoldManifolds
