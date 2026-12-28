module
public import Solution.Pairs.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two common integrals for three independently timed tests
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

def layerMass (p : Data) (A : ℝ → ℝ) (e τ : ℝ) (j : ℕ) :=
  layerSize p A e τ j p.R.f + layerSize p A e τ j p.R.g

def diagonalIntegral (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical)
    (j : ℕ) (F : Scalar) (t : ℝ) := ∫ s in τ..t, waveSource p n e τ A k j j F s

def diagonalTrace (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical)
    (j m : ℕ) (t : ℝ) :=
  waveSource p n e τ A k j j p.R.f t - entryLine p m*(e*waveSource p n e τ A k j j p.R.g t)

def traceCost (p : Data) (C D₀ : ℝ) := lineCap p C*(formCost p C D₀+1)
def averageCost (p : Data) (C D₀ : ℝ) := transportCost p C D₀+traceCost p C D₀

theorem timed_integrals (hf : ContinuousOn φ (Icc τ T)) (hg : ContinuousOn ψ (Icc τ T))
    (ht : t ∈ Icc τ T) (hu : u ∈ Icc τ T) (hd : 0 < D₀) (hh : 0 ≤ H)
    (ha : ∀ s ∈ Icc τ T, |φ s-ψ s| ≤ H*fade D₀ (s-τ))
    (hb : ∀ s ∈ Icc τ T, |ψ s| ≤ B) :
    |(∫ s in τ..t, φ s) - ∫ s in τ..u, ψ s| ≤ H*D₀⁻¹+B*|t-u| := by
  refine (abs_sub_le _ (∫ s in τ..t, ψ s) _).trans (add_le_add ?_ ?_)
  · rw [← intervalIntegral.integral_sub
      ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
    exact fade_majorant hd hh ht.1 fun s hs => ha s (Icc_subset_Icc_right ht.2 hs)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    ((hg.mono (uIcc_subset_Icc hu ht)).intervalIntegrable),add_sub_cancel_left,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
    (Real.norm_eq_abs _).le.trans (hb _ (uIcc_subset_Icc hu ht (uIoc_subset_uIcc hs)))

theorem HighZone.mass (h : HighZone p C e j) (A : ℝ → ℝ) (τ : ℝ) :
    0 < layerMass p A e τ j := add_pos (h.layer_size _ _ _) (h.layer_size _ _ _)

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem line_one : 1 ≤ lineCap p C := le_add_of_nonneg_left (g.tilt Nat.one_pos).le

theorem initial_cap (hk : keeps n m) : |entryLine p m| ≤ lineCap p C := by
  rw [← g.ratio_start hk]
  exact (g.ratio_cap hk (left_mem_Icc.mpr g.endTime.1)).trans (le_add_of_nonneg_right zero_le_one)

theorem trace_nn (hd : 0 ≤ D₀) : 0 ≤ traceCost p C D₀ :=
  mul_nonneg g.line_pos.le (add_nonneg (g.form_nn hd) zero_le_one)

variable (d₀ : CubicForces p l K b C M D₀ H) (h : HighZone p C e j)
  (hk' : keeps n j) (hk₀ : keeps n m)
include d₀ h hk' hk₀

theorem trace_diff (hi : Neighbors i j) (hk : keeps n i) (hm : m ≤ 2)
    (ht : t ∈ Icc τ T) :
    |rowIntegrand p n e τ A k i j m t-diagonalTrace p n e τ A k j m t| ≤
      transportCost p C D₀*(spacing j+layerTime p e j)*layerMass p A e τ j*highFade p e j (t-τ) := by
  have h₁ : |(1:ℝ)| ≤ lineCap p C := by rw [abs_one]; exact g.line_one
  have hf := g.transport h d₀.budget4.scalar.1 hi hk hk' hk₀ hm ht h₁ h₁
    (by rw [sub_self,abs_zero]; exact mul_nonneg g.slope_pos.le (sub_nonneg.mpr ht.1))
  have hg := g.transport h d₀.budget4.scalar.2 hi hk hk' hk₀ hm ht
    ((g.ratio_cap hk₀ ht).trans (le_add_of_nonneg_right zero_le_one)) (g.initial_cap hk₀)
    (g.ratio_motion hk₀ hm ht)
  rw [mul_one,one_mul] at hf
  let W := normalWeight p n e τ A k m t
  let R := waveRatio p n e τ A k m t
  let F := waveSource p n e τ A k i j p.R.f t
  let G := waveSource p n e τ A k i j p.R.g t
  let f := waveSource p n e τ A k j j p.R.f t
  let g' := waveSource p n e τ A k j j p.R.g t
  rw [show rowIntegrand p n e τ A k i j m t-diagonalTrace p n e τ A k j m t =
    (W*F-f)-e*(W*R*G-entryLine p m*g') by
      unfold rowIntegrand diagonalTrace W F f R G g'; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos h.rate.1,layerMass,mul_add,add_mul]
  exact add_le_add hf ((mul_le_of_le_one_left (abs_nonneg _) h.rate.2).trans hg)

theorem trace_bound (ht : t ∈ Icc τ T) :
    |diagonalTrace p n e τ A k j m t| ≤ traceCost p C D₀*layerMass p A e τ j := by
  have hs {f : Scalar} (hf : ScalarBudget (l+4) b D₀ f) :
      |waveSource p n e τ A k j j f t| ≤ (formCost p C D₀+1)*layerSize p A e τ j f :=
    (g.source_le h hf h.self hk' hk' ht).trans (mul_le_of_le_one_right
      (mul_nonneg (add_nonneg (g.form_nn hf.1) zero_le_one) (h.layer_size _ _ _).le)
      (pow_le_one₀ (highFade_pos _ _ _ _).le (h.fade_le (sub_nonneg.mpr ht.1))))
  unfold diagonalTrace traceCost layerMass
  refine (abs_sub _ _).trans ?_
  rw [mul_add,mul_assoc,mul_assoc (lineCap p C),abs_mul,abs_mul,abs_of_pos h.rate.1]
  exact add_le_add ((le_mul_of_one_le_left (abs_nonneg _) g.line_one).trans
    (mul_le_mul_of_nonneg_left (hs d₀.budget4.scalar.1) g.line_pos.le))
    (mul_le_mul (g.initial_cap hk₀)
      ((mul_le_of_le_one_left (abs_nonneg _) h.rate.2).trans (hs d₀.budget4.scalar.2))
      (mul_nonneg h.rate.1.le (abs_nonneg _)) g.line_pos.le)

theorem compare_trace (hi : Neighbors i j) (hk : keeps n i) (hm : m ≤ 2)
    (ht : t ∈ Icc τ T) (hu : u ∈ Icc τ T) (htu : |t-u| ≤ spacing j*layerTime p e j) :
    |(∫ s in τ..t, rowIntegrand p n e τ A k i j m s) -
      (diagonalIntegral p n e τ A k j p.R.f u -
        entryLine p m*(e*diagonalIntegral p n e τ A k j p.R.g u))| ≤
      averageCost p C D₀*(spacing j+layerTime p e j)*layerMass p A e τ j*layerTime p e j := by
  have hf := g.source_cont hi.second hi.second hk' hk' d₀.budget4.scalar.1
  have hg := g.source_cont hi.second hi.second hk' hk' d₀.budget4.scalar.2
  have hc : ContinuousOn (diagonalTrace p n e τ A k j m) (Icc τ T) :=
    hf.sub ((hg.const_mul e).const_mul _)
  have hz := h.spacing_pos
  have hd := h.layer
  have he := h.mass A τ
  have hx := g.transport_nn d₀.budget4.scalar.1.1
  have hy := g.trace_nn d₀.budget4.scalar.1.1
  have hb := timed_integrals (g.integrand_cont d₀ hi.first hi.second hk hk' hk₀)
    hc ht hu h.pos (by positivity : 0 ≤ transportCost p C D₀*(spacing j+layerTime p e j)*
      layerMass p A e τ j) (fun _ hs => g.trace_diff d₀ h hk' hk₀ hi hk hm hs)
        (fun _ hs => g.trace_bound d₀ h hk' hk₀ hs)
  have hi' : (∫ s in τ..u, diagonalTrace p n e τ A k j m s) =
      diagonalIntegral p n e τ A k j p.R.f u -
        entryLine p m*(e*diagonalIntegral p n e τ A k j p.R.g u) := by
    unfold diagonalTrace diagonalIntegral
    rw [intervalIntegral.integral_sub
      ((hf.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
      ((((hg.const_mul e).const_mul (entryLine p m)).mono
        (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [← hi']
  refine hb.trans ?_
  unfold averageCost
  rw [add_mul,add_mul,add_mul]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (htu.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hd.le) hd.le)) (mul_nonneg hy he.le)).trans_eq (by ring)

end WaveLaunch

end FoldManifolds
