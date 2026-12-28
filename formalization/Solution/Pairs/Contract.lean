module
public import Solution.Pairs.Normal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of neighboring slopes without time rescaling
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

theorem WaveMatrix.riccati_sub (W₀ : WaveMatrix) (e L H t x y : ℝ) :
    W₀.riccati e L t x - W₀.riccati e H t y =
      (-(1-e)*L+W₀.a t-e*(W₀.c t*(x+y)+W₀.d t))*(x-y) +
        (1-e)*(H-L)*y := by
  rw [riccati_eq,riccati_eq]
  ring

theorem WaveLaunch.contract (g : WaveLaunch p n l K b C M e τ T δ A k)
    (hi : 0 < i) (ht : t ∈ Icc τ T) (hx : |a| ≤ waveTilt p C 1) (hy : |r| ≤ waveTilt p C 1) :
    let W₀ := waveMatrix p A e
    (-(1-e)*μ p i + W₀.a t - e*(W₀.c t*(a+r)+W₀.d t)) ≤ -(μ p i/4) := by
  intro W₀
  have hi' := g.cone hi
  have hw : |W₀.c t*(a+r)+W₀.d t| ≤ 2*waveDrag p C := by
    have ha := (g.cap.linear ht hx).2
    have hd : |W₀.c t*r| ≤ C*waveTilt p C 1 := by
      rw [abs_mul]
      exact mul_le_mul (g.cap.bound _ ht).2.2.1 hy (abs_nonneg _) g.cap.positive.le
    rw [mul_add,add_right_comm]
    refine (abs_add_le _ _).trans ?_
    change |W₀.c t*a+W₀.d t| ≤ C*(waveTilt p C 1+1) at ha
    unfold waveDrag; linarith only [ha,hd,g.cap.positive]
  linarith only [hi'.stiff,hi'.slope _ ht,mul_le_mul_of_nonneg_left
    (abs_le.mp hw).1 g.small.1.le,mul_pos g.small.1 hi'.freq]

theorem damped_trap (hL : 0 < L) (hc : ContinuousOn φ (Icc τ T)) (h₀ : |φ τ| ≤ R)
    (hd : ∀ t ∈ Ioo τ T, ∃ a b, a ≤ -L ∧ |b| ≤ L*R ∧ HasDerivAt φ (a*φ t+b) t)
    (ht : t ∈ Icc τ T) : |φ t| ≤ R := by
  have hr := (abs_nonneg _).trans h₀
  have hh (σ : ℝ) (hs : |σ| = 1) : σ*φ t ≤ R := by
    have hi : σ*φ τ ≤ R :=
      (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact h₀)
    refine sub_nonpos.mp (nonpos_of_deriv_on_positive (φ := fun u => σ*φ u-R)
      ((hc.const_mul σ).sub continuousOn_const) (sub_nonpos.mpr hi) ?_ ht)
    intro s hu hv
    have hv' := (sub_pos.mp hv).le
    obtain ⟨a,b,ha,hb,hf⟩ := hd s hu
    have hσ : σ*b ≤ L*R := (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact hb)
    refine ⟨_,?_,(hf.const_mul σ).sub_const R⟩
    linarith only [hσ,mul_le_mul_of_nonneg_right ha (hr.trans hv'),
      mul_le_mul_of_nonneg_left hv' hL.le]
  exact abs_le.mpr ⟨by linarith [hh (-1) (by simp)],by simpa using hh 1 (by simp)⟩

theorem root_difference (hs : Sections p) (hL : 0 < p.L) (hc : 0 < C)
    (hi : 0 < i) (hij : i ≤ j) :
    |rootSlope p i-rootSlope p j| ≤ (μ p j-μ p i)*waveTilt p C j/μ p i := by
  have hi' := μ_pos p hL hi
  have hm := μ_mono p hij
  have hd := hs.2.2.2.2.1
  have hx : 0 < μ p i-pb p := by linarith
  have hy : 0 < μ p j-pb p := by linarith
  have he : rootSlope p i-rootSlope p j =
      (μ p j-μ p i)*(qb p/(μ p j-pb p))/(μ p i-pb p) := by
    unfold rootSlope
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_div,abs_of_nonneg (sub_nonneg.mpr hm),abs_of_pos hx,
    abs_of_pos hy]
  have hk : |qb p|/(μ p j-pb p) ≤ waveTilt p C j :=
    (div_le_div_of_nonneg_left (abs_nonneg _) (hi'.trans_le hm)
      (by linarith : μ p j ≤ μ p j-pb p)).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (hi'.trans_le hm).le)
  exact div_le_div₀
    (mul_nonneg (sub_nonneg.mpr hm) ((by positivity : 0 ≤ |qb p|/(μ p j-pb p)).trans hk))
    (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hm)) hi' (by linarith)


theorem WaveLaunch.ratio_diff (g : WaveLaunch p n l K b C M e τ T δ A k)
    (hi : 0 < i) (hij : i ≤ j) (hk : keeps n i) (hk' : keeps n j) (ht : t ∈ Icc τ T) :
    |waveRatio p n e τ A k i t-waveRatio p n e τ A k j t| ≤
      4*((μ p j-μ p i)*waveTilt p C j/μ p i) := by
  have hj := hi.trans_le hij
  have hm := μ_mono p hij
  have hL := μ_pos p g.length hi
  have hf := g.ratio_line hk
  have hg := g.ratio_line hk'
  refine damped_trap (φ := waveRatio p n e τ A k i - waveRatio p n e τ A k j)
    (L := μ p i/4) (by positivity) (hf.cont.sub hg.cont) ?_ ?_ ht
  · rw [Pi.sub_apply,g.ratio_start hk,g.ratio_start hk',entryLine,entryLine,
      ite_eq_right hi.ne',ite_eq_right hj.ne']
    have hu := root_difference g.domain.sections g.length g.cap.positive hi hij
    linarith only [hu,abs_nonneg (rootSlope p i-rootSlope p j)]
  intro s hs
  have hu := Ioo_subset_Icc_self hs
  have h₁ := hf.ode s hs
  have h₂ := hg.ode s hs
  rw [WaveMatrix.row,ite_eq_right hi.ne'] at h₁
  rw [WaveMatrix.row,ite_eq_right hj.ne'] at h₂
  have hx := h₁.sub h₂
  rw [WaveMatrix.riccati_sub] at hx
  refine ⟨_,_,g.contract hi hu (g.ratio_cap hk hu) (g.ratio_cap hk' hu),?_,hx⟩
  have hh : |1-e| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr g.one)]; linarith [g.small.1]
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm),
    show μ p i/4 * (4*((μ p j-μ p i)*waveTilt p C j/μ p i)) =
      (μ p j-μ p i)*waveTilt p C j by field_simp]
  exact mul_le_mul (mul_le_of_le_one_left (sub_nonneg.mpr hm) hh)
    (g.ratio_bound hj hk' hu) (abs_nonneg _) (sub_nonneg.mpr hm)


end FoldManifolds
