module
public import Solution.Delay.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform delay bound from a backward window of length proportional to ε⁻¹ᐟ³
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {K b C M e t u v s r a c A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
variable {f F G φ ψ Ω φ' ψ' : ℝ → ℝ} {α β γ Δ R₀ ι ρ D₃ D₄ T t₀ t₁ s₀ s₁ : ℝ}
variable {x y : X} {Y Z : Path} {z w z' : W}
variable {d : FrozenPlan p K} {a' b' : ℝ}
variable {h : BranchPlan d} {ζ : ℝ → W}

def sweepRate (h : BranchPlan d) (c : ℝ) := min c (c*(h.c/2))
def sweepGain (h : BranchPlan d) (c L : ℝ) := (L/c+1)+2*(Real.pi/sweepRate h c)

theorem sweepRate_pos (h : BranchPlan d) (hc : 0 < c) : 0 < sweepRate h c :=
  lt_min hc (mul_pos hc (half_pos h.cpos))

theorem sweepGain_pos (h : BranchPlan d) (hc : 0 < c) (hL : 0 < L) :
    0 < sweepGain h c L := by
  have := sweepRate_pos h hc
  unfold sweepGain
  positivity

namespace Sweep
variable (g : Sweep h n r c L e t₀ u φ ψ ζ)
include g

theorem excess (ht : t ∈ Icc t₀ u) (hs : s ∈ Icc t₀ t) :
    h.clipped n (φ t) (ζ t) - clock p e t + h.c/2*(φ s-min (φ t) (h.af n (ζ t)))^2
      ≤ d.B n (par (φ s) (ζ s)) - clock p e s + 2*(e*(t-s)) := by
  have hi := Icc_subset_Icc_right ht.2 hs
  have hd := h.clipped_growth n ((g.wave _ ht).trans_le g.radius.2)
    (g.size _ ht) (g.size _ hi) (g.mean hi ht hs.2)
  have hw := (abs_le.mp (h.B_wave n (g.size _ hi) g.radius.2 (g.wave _ ht) (g.wave _ hi))).2
  have hh := (mul_le_of_le_one_left (norm_nonneg (ζ t-ζ s)) g.weak).trans (g.speed _ hi _ ht)
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hh
  unfold clock
  linarith

theorem fast (ht : t ∈ Icc t₀ u) (hs : s ∈ Icc t₀ t)
    (hw : t ≤ s + Real.pi/sweepRate h c/foldScale e)
    (hex : sweepGain h c L*foldScale e^2 ≤ h.clipped n (φ t) (ζ t)-clock p e t) :
    sweepRate h c*(foldScale e^2+(φ s-min (φ t) (h.af n (ζ t)))^2) ≤ ψ s := by
  have hc := g.positive
  have he := g.step.1
  have hL := g.cost
  have hi := Icc_subset_Icc_right ht.2 hs
  have hh := g.excess ht hs
  have hw' := fold_window_time he (sweepRate_pos h hc) hw
  unfold sweepGain at hex
  let D₀ := (φ s-min (φ t) (h.af n (ζ t)))^2
  have hp : 0 ≤ D₀ := sq_nonneg _
  have hd : (L/c+1)*foldScale e^2 + h.c/2*D₀ ≤
      d.B n (par (φ s) (ζ s))-clock p e s := by
    unfold D₀
    linarith only [hh,hex,hw']
  have hv := (g.signed n _ (g.size _ hi) _ (g.wave _ hi) _ (g.value _ hi)).1
    (sub_nonneg.mp ((show 0 ≤ (L/c+1)*foldScale e^2 + h.c/2*D₀ by
      have := h.cpos; positivity).trans hd))
  have hd' := (mul_le_mul_of_nonneg_left hd hc.le).trans hv
  have hk := (abs_le.mp (g.close _ hi)).1
  have h₁ := mul_le_mul_of_nonneg_left (foldScale_order p g.step).1 hL.le
  have h₂ := mul_le_mul_of_nonneg_right (show sweepRate h c ≤ c from min_le_left _ _)
    (sq_nonneg (foldScale e))
  have h₃ := mul_le_mul_of_nonneg_right (show sweepRate h c ≤ c*(h.c/2) from min_le_right _ _) hp
  have h₄ : c*(L/c*foldScale e^2) = L*foldScale e^2 := by field_simp
  change sweepRate h c*(foldScale e^2+D₀) ≤ ψ s
  linarith only [h₁,h₂,h₃,h₄,hk,hd']

theorem delay_estimate (ht : t ∈ Icc t₀ u)
    (hs : t₀ ≤ t-Real.pi/sweepRate h c/foldScale e) :
    |h.clipped n (φ t) (ζ t)-clock p e t| ≤ sweepGain h c L*foldScale e^2 := by
  have hc := g.positive
  have hr := sweepRate_pos h hc
  refine abs_le.mpr ⟨?_,?_⟩
  · have hl : L/c ≤ sweepGain h c L := by
      unfold sweepGain
      linarith [div_pos Real.pi_pos hr]
    have hh := mul_le_mul hl (foldScale_order p g.step).1 g.step.1.le
      (sweepGain_pos h hc g.cost).le
    linarith [g.lower ht]
  · by_contra! hx
    exact short_window (g.curve.restrict le_rfl ht.2) g.step.1 hr hs (fun x hh =>
      g.fast ht ⟨hs.trans hh.1.le,hh.2.le⟩ (by linarith [hh.1]) hx.le)

end Sweep

end FoldManifolds
