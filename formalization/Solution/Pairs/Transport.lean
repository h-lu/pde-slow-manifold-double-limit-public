module
public import Solution.Pairs.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of each transported source with its diagonal trace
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


def lineCap (p : Data) (C : ℝ) := waveTilt p C 1+1
def multiplierCost (p : Data) (C : ℝ) := normalCap p C*lineCap p C + slopeCap p C
def transportCost (p : Data) (C D₀ : ℝ) :=
  multiplierCost p C*(formCost p C D₀+1) + lineCap p C * sourceShift p C D₀

theorem transport_product (hv : |a| ≤ R) (hh : |d| ≤ R) (hs : 0 ≤ s)
    (he : 0 ≤ η) (hm : s*η ≤ Δ) (hx : η ≤ 1)
    (hw : |c-1| *η ≤ L*s) (hr : |a-d| ≤ K*s)
    (hf : |α| ≤ H*B*η^5) (hg : |α-β| ≤ M*θ*B*η^4)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hH : 0 ≤ H) (hM : 0 ≤ M) (hb : 0 ≤ B)
    (ht : 0 ≤ θ) :
    |c*a*α-d*β| ≤ ((L*R+K)*H+R*M)*(θ+Δ)*B*η := by
  have hR := (abs_nonneg a).trans hv
  have hD := (mul_nonneg hs he).trans hm
  have ha : |c*a-d| *η ≤ (L*R+K)*s := by
    have h := scalar_product_diff c a 1 d
    rw [one_mul,abs_one,one_mul] at h
    linarith only [mul_le_mul_of_nonneg_right h he,
      mul_le_mul hw hv (abs_nonneg _) (by positivity),
      mul_le_of_le_one_right (abs_nonneg (a-d)) hx,hr]
  have hi := scalar_product_diff (c*a) α d β
  have hi₂ := mul_le_mul hh hg (abs_nonneg _) hR
  have hg' := mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one he hx (by decide : 1 ≤ 4)).trans_eq (pow_one η))
    (by positivity : 0 ≤ R*M*θ*B)
  have hf' : |c*a-d| *|α| ≤ (L*R+K)*H*Δ*B*η := by
    have hf₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one he hx (by decide : 3 ≤ 5)) (show 0 ≤ H*B by positivity)
    have hi' := mul_le_mul_of_nonneg_left (hf.trans hf₁) (abs_nonneg (c*a-d))
    linarith only [hi',mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ H*B*η^2),
      mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (L*R+K)*H*B*η)]
  linarith only [hi,hf',hi₂,hg',show 0 ≤ (L*R+K)*H*θ*B*η by positivity,
    show 0 ≤ R*M*Δ*B*η by positivity]

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem line_pos : 0 < lineCap p C := add_pos (g.tilt Nat.one_pos) zero_lt_one

theorem transport_nn (hd : 0 ≤ D₀) : 0 ≤ transportCost p C D₀ := by
  have := g.line_pos
  have := g.normal_pos
  have := g.slope_pos
  have := g.form_nn hd
  have := g.sourceShift_nn hd
  unfold transportCost multiplierCost; positivity

theorem transport (h : HighZone p C e j) (hf : ScalarBudget (l+4) b D₀ f₀)
    (hi : Neighbors i j) (hk : keeps n i) (hk' : keeps n j)
    (hk₀ : keeps n m) (hm : m ≤ 2) (ht : t ∈ Icc τ T)
    (ha : |a| ≤ lineCap p C) (hd : |d| ≤ lineCap p C) (hr : |a-d| ≤ slopeCap p C*(t-τ)) :
    |normalWeight p n e τ A k m t*a*waveSource p n e τ A k i j f₀ t -
      d*waveSource p n e τ A k j j f₀ t| ≤
      transportCost p C D₀*(spacing j+layerTime p e j)*layerSize p A e τ j f₀*
        highFade p e j (t-τ) :=
  transport_product ha hd (sub_nonneg.mpr ht.1) (highFade_pos _ _ _ _).le
    (h.moment _) (h.fade_le (sub_nonneg.mpr ht.1)) (g.factor_diff h hk₀ hm ht) hr
    (g.source_le h hf hi hk hk' ht) (g.source_neighbor h hf hi hk hk' ht)
    g.slope_pos.le g.normal_pos.le (add_nonneg (g.form_nn hf.1) zero_le_one)
    (g.sourceShift_nn hf.1) (h.layer_size _ _ _).le h.spacing_pos.le

end WaveLaunch

end FoldManifolds

