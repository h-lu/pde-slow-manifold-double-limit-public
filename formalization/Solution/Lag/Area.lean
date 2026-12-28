module
public import Solution.Capture.Delay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area comparison without differentiating the inverse of a fold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}

theorem truncated_shift (hf : Continuous φ) (hb : ∀ x, |φ x| ≤ b) (hp : 0 ≤ b)
    (hd : 0 ≤ d) (hu : τ ≤ u) (hc : ContinuousOn ψ (Icc τ u))
    (hs : ∀ x ∈ Icc τ u, ψ x ≤ 2*b)
    (hg : ∀ x ∈ Icc τ (u-d), ψ x ≤ φ (x+d)-φ x) :
    (∫ r in τ..u, ψ r) ≤ 4*b*d := by
  let v := max τ (u-d)
  have hv : v ∈ Icc τ u := ⟨le_max_left _ _,max_le hu (sub_le_self _ hd)⟩
  have hi := (hc.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc
    (μ := volume) hv.1
  have hj := (hc.mono (Icc_subset_Icc_left hv.1)).intervalIntegrable_of_Icc
    (μ := volume) hv.2
  have hh : (∫ r in τ..v, ψ r) ≤ 2*b*d := by
    rcases le_total (u-d) τ with he|he
    · rw [show v = τ from max_eq_left he,intervalIntegral.integral_same]
      positivity
    rw [show v = u-d from max_eq_right he]
    exact shifted_area hf hb hd he (hc.mono (Icc_subset_Icc_right (sub_le_self _ hd))) hg
  have hs' : (∫ r in v..u, ψ r) ≤ ∫ _ in v..u, 2*b :=
    intervalIntegral.integral_mono_on hv.2 hj intervalIntegrable_const
      (fun x hx => hs x (Icc_subset_Icc_left hv.1 hx))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hs'
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  have hv' : u-v ≤ d := by linarith [show u-d ≤ v from le_max_right _ _]
  linarith only [hh,hs',mul_le_mul_of_nonneg_right hv' (show 0 ≤ 2*b by positivity)]

theorem between_area (hy : ContinuousOn (aMean ∘ Y) (Icc τ u))
    (hz : ContinuousOn (aMean ∘ Z) (Icc τ u)) (hd : 0 ≤ d) (hu : τ ≤ u)
    (hm : MonotoneOn (aMean ∘ Y) (Icc τ u)) (hm' : MonotoneOn (aMean ∘ Z) (Icc τ u))
    (hb : ∀ x ∈ Icc τ u, |aMean (Y x)| ≤ b) (hb' : ∀ x ∈ Icc τ u, |aMean (Z x)| ≤ b)
    (ha : ∀ x ∈ Icc τ (u-d), aMean (Y x) ≤ aMean (Z (x+d)))
    (ha' : ∀ x ∈ Icc τ (u-d), aMean (Z x) ≤ aMean (Y (x+d))) :
    (∫ r in τ..u, meanDistance Y Z r) ≤ 4*b*d := by
  have h₁ : Continuous (lowerTrace τ u u Y Z) :=
    (hy.comp_continuous (clamp_cont _ _) fun _ => clamp_mem hu _).inf
      (hz.comp_continuous (clamp_cont _ _) fun _ => clamp_mem hu _)
  have h₂ (x) : |lowerTrace τ u u Y Z x| ≤ b := by
    have hl := hb _ (clamp_mem hu x)
    have hr := hb' _ (clamp_mem hu x)
    exact abs_le.mpr ⟨le_min (abs_le.mp hl).1 (abs_le.mp hr).1,
      (min_le_left _ _).trans (abs_le.mp hl).2⟩
  refine truncated_shift h₁ h₂ ((abs_nonneg _).trans (h₂ τ)) hd hu (hy.sub hz).abs
    (fun x hx => (abs_sub _ _).trans (by linarith [hb x hx,hb' x hx])) ?_
  intro x hx
  have h₃ := Icc_subset_Icc_right (sub_le_self _ hd) hx
  have h₄ : x+d ∈ Icc τ u := ⟨hx.1.trans (le_add_of_nonneg_right hd),le_sub_iff_add_le.mp hx.2⟩
  have h₅ := hm h₃ h₄ (le_add_of_nonneg_right hd)
  have h₆ := hm' h₃ h₄ (le_add_of_nonneg_right hd)
  rw [meanDistance,abs_sub_comm,← max_sub_min_eq_abs,lowerTrace,lowerTrace,clamp_eq h₃,clamp_eq h₄]
  exact sub_le_sub (le_min (max_le h₅ (ha' _ hx)) (max_le (ha _ hx) h₆)) le_rfl

end FoldManifolds
