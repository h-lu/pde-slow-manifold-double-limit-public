module
public import Solution.Pairs.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection of the mixed pulse before the actual observation time is known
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


def testFloor (p : Data) (L B : ℝ) (j : ℕ) :=
  waveWeight p j^2/2*(spacing j^4/(2*L*B))

theorem TestRange.positive (h : TestRange p C D₀ L B e j) :
    0 < testFloor p L B j := by
  have := h.layerConstant
  have := h.matrixConstant
  have := h.spacing_pos
  have := waveWeight_pos p j
  unfold testFloor; positivity

theorem WavePair.weight_lower (g : WavePair p n l K b C M e τ T δ N D₀ H A k i j Y)
    (hi : i ≤ j) : waveWeight p j^2/2 ≤ pairWeight p i j (beat i j) := by
  refine (pairWeight_floor g.order g.length g.first hi).trans_eq ?_
  rw [pairWeight,pairWeight,triple_difference g.length g.second g.first,
    triple_difference g.length g.first g.second,show beat i j = beat j i by unfold beat; omega,
    mul_comm (waveWeight p i)]

structure WitnessPulse (p : Data) (n l : ℕ) (K b C M e τ T δ N D₀ H : ℝ) (A : ℝ → ℝ)
    (k : Critical) (i j : ℕ) (Y : Path) (L B u : ℝ) : Prop
    extends WavePair p n l K b C M e τ T δ N D₀ H A k i j Y where
  tests : TestRange p C D₀ L B e j
  near : Neighbors i j
  reference : u ∈ Icc τ T
  lower : ∀ t ∈ Icc τ T, |t-u| ≤ spacing j*layerTime p e j →
    testFloor p L B j ≤ Real.exp (normalCap p C*(t-τ))*
      |transverse p n e τ A k (beat i j) Y t|

theorem WaveLaunch.witness (g : WaveLaunch p n l K b C M e τ T δ A k)
    (d₀ : CubicForces p l K b C M D₀ H) (h₀ : RootStability p δ N)
    (h : TestRange p C D₀ L B e j) (hk : keeps n j)
    (hu : u ∈ Icc τ T) (hu' : layerTime p e j ≤ u-τ) :
    ∃ i Y, WitnessPulse p n l K b C M e τ T δ N D₀ H A k i j Y L B u := by
  obtain ⟨m,hm,ha⟩ := g.choose_low d₀ h hk hu hu'
  have hi := h.near hm
  obtain ⟨Y,hY⟩ := d₀.mixed g (modeLabel (j-m)) (modeLabel j)
  have wh : WavePair p n l K b C M e τ T δ N D₀ H A k (j-m) j Y :=
    ⟨g,h₀,d₀,hi.first,hi.second,low_keep hk hi.below,hk,hY⟩
  refine ⟨_,_,wh,h,hi,hu,fun t ht htu => ?_⟩
  have hp : 0 < normalWeight p n e τ A k (beat (j-m) j) t := reverseGrowth_pos _ _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.factor_le wh.difference_kept hi.beat_le ht)
    (abs_nonneg _))
  rw [← abs_of_pos hp,← abs_mul,wh.identity wh.difference_kept ht,abs_mul,
    abs_of_pos (pairWeight_pos g.length hi.first hi.second)]
  have hl := h.layerConstant
  have hb := h.matrixConstant
  exact mul_le_mul (wh.weight_lower hi.below) (by
    rw [hi.beat_eq,show j-(j-m) = m by have := h.large; omega]
    exact ha t ht htu) (by positivity) (pairWeight_pos g.length hi.first hi.second).le

theorem Sections.test_range (hs : Sections p) (hL : 0 < p.L) (C D₀ : ℝ) :
    ∃ L B : ℝ, 0 < L ∧ 0 < B ∧ ∀ᶠ j in atTop, ∀ e, HighZone p C e j →
      2*B*testCost p C D₀ L*spacing j ≤ e^4 → TestRange p C D₀ L B e j := by
  obtain ⟨L,hL',hl⟩ := hs.elliptic_scale hL
  obtain ⟨B,hB,hb⟩ := hs.low_independent hL
  refine ⟨L,B,hL',hB,?_⟩
  filter_upwards [hl] with j hj e he hd using ⟨he,hL',hB,hj,hb,hd⟩

end FoldManifolds

