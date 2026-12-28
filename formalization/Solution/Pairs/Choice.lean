module
public import Solution.Pairs.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A low frequency witnessing the turn throughout a small interval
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


structure TestRange (p : Data) (C D₀ L B e : ℝ) (j : ℕ) : Prop extends HighZone p C e j where
  layerConstant : 0 < L
  matrixConstant : 0 < B
  elliptic : EllipticScale p j L
  independent : ∀ x y z H : ℝ, (∀ m ≤ 2, |lowTest p m x y z| ≤ H) →
    |x|+|y|+|z| ≤ B*H
  separated : 2*B*testCost p C D₀ L*spacing j ≤ e^4

theorem low_keep (hk : keeps n j) (hi : i ≤ j) : keeps n i :=
  hk.imp_right (hi.trans_lt ·)

theorem TestRange.near (h : TestRange p C D₀ L B e j) (hm : m ≤ 2) :
    Neighbors (j-m) j := ⟨h.large,Nat.sub_le _ _,by omega⟩

theorem test_absorb {x : ℝ} (he : 0 < e) (hL : 0 < L) (hB : 0 < B)
    (hx : 0 ≤ x) (hc : 2*B*C ≤ e^4)
    (ha : x ≤ B*(θ+C*x/e^4)) (hb : r ≤ L*x) :
    r/(2*L*B) ≤ θ := by
  have hi : 2*B*(C*x/e^4) ≤ x := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc hx]
  rw [div_le_iff₀ (by positivity)]
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_left ha hL.le,
    mul_le_mul_of_nonneg_left hi hL.le])

theorem WaveLaunch.choose_low (g : WaveLaunch p n l K b C M e τ T δ A k)
    (d₀ : CubicForces p l K b C M D₀ H) (h : TestRange p C D₀ L B e j)
    (hk : keeps n j) (hu : u ∈ Icc τ T) (hu' : layerTime p e j ≤ u-τ) :
    ∃ m ≤ 2, ∀ t ∈ Icc τ T, |t-u| ≤ spacing j*layerTime p e j →
      spacing j^4/(2*L*B) ≤ |pairTest p n e τ A k (j-m) j m t| := by
  let X := ellipticPair p j j
  let Y := diagonalIntegral p n e τ A k j p.R.f u
  let Z := e*diagonalIntegral p n e τ A k j p.R.g u
  let V := |X|+|Y|+|Z|
  let D := testCost p C D₀ L*spacing j
  have hv : 0 ≤ V := by unfold V; positivity
  have he := h.rate.1
  have hl := h.layerConstant
  have hb := h.matrixConstant
  have hc : 2*B*D ≤ e^4 := by unfold D; linarith only [h.separated]
  obtain ⟨m,hm,hmax⟩ := (finite_Iic (2:ℕ)).isCompact.exists_isMaxOn
    (show (Iic (2:ℕ)).Nonempty from ⟨2,mem_Iic.mpr le_rfl⟩) (continuous_of_discreteTopology (f := fun m => |lowTest p m X Y Z|)).continuousOn
  change m ≤ 2 at hm
  refine ⟨m,hm,fun t ht hd => ?_⟩
  let a := pairTest p n e τ A k (j-m) j m t
  have ha : e^4*|a-lowTest p m X Y Z| ≤ D*V :=
    g.comparison d₀ h.toHighZone hl h.elliptic hk (h.near hm)
      (low_keep hk (Nat.sub_le _ _)) (low_keep hk (hm.trans
        (by have := h.large; omega))) hm ht hu hu' hd
  have hi : |lowTest p m X Y Z| ≤ |a|+D*V/e^4 := by
    have hh : |a-lowTest p m X Y Z| ≤ D*V/e^4 :=
      (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le ha)
    have hx := abs_sub a (a-lowTest p m X Y Z)
    rw [sub_sub_cancel] at hx
    exact hx.trans (add_le_add_right hh _)
  exact test_absorb he hl hb hv hc (h.independent X Y Z _ (fun i hi' =>
    (hmax (mem_Iic.mpr hi')).trans hi)) (h.elliptic.floor.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg Y)).trans (le_add_of_nonneg_right (abs_nonneg Z))) hl.le))

end FoldManifolds
