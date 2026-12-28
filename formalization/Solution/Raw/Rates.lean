module
public import Solution.Raw.Intrinsic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Both sharp Hausdorff bounds for the prescribed entrance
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
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}
variable {m₂ : Raw} {v₁ : D}

theorem raw_estimates {x y a b : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hd : 0 < d) (hD : 0 < D₁)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : c*b ≤ x) (hx' : x ≤ H*b) (hy : c*b ≤ y)
    (hu : y ≤ x+D₁*a) (hl : d*a ≤ x+y) :
    let c' := min c (c*d/(c+H+d))
    let C' := H+D₁
    Sharp c' C' x b ∧ Sharp c' C' y (a+b) := by
  refine ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hb).trans hx,
    hx'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hb)⟩,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg ha hb)).trans
      (two_scale_lower hc hH hd hy (hl.trans (add_le_add_left hx' _))),?_⟩
  linarith only [hx',hu,mul_nonneg hH.le ha,mul_nonneg hD.le hb]

theorem RawSeries.rates (h : RawSeries j₀ R₀ δ M C S) (ha : q.branch.A ≤ q.block.Y)
    {j₁ : ComparisonPlan j₀} (ht : j₁.tube R₀)
    (hi : ∃ d > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), RawIntrinsic {p with r := R₀} S d e) :
    ∀ᶠ E₀ in 𝓝[>] (0:ℝ), RawRates {p with r := R₀} (S.narrow E₀) := by
  obtain ⟨d,hd,h₁⟩ := hi
  obtain ⟨D,hD,h₂⟩ := h.singular_pair ht
  obtain ⟨H,hH,h₃⟩ := h.rank_upper
  let P := {p with r := R₀}
  let Z := singularSet P pde (S.crit pde)
  have hz : healthy Z := (h.core ha).healthy q.domain.entry h.radius.1 _
  filter_upwards [Ioc_mem_nhdsGT h.size.1,eventually_smaller h₁,h₂] with E hE h₄ h₅ s hs
  let c := omissionConstant P s
  have hc : 0 < c := omissionConstant_pos (p := P) h.radius.1 s
  refine ⟨min c (c*d/(c+H+d)),lt_min hc (by positivity),H+D,add_pos hH hD,?_⟩
  intro e he n hn
  have he' : e ∈ Ioc 0 S.ε₀ := Ioc_subset_Ioc_right hE.2 he
  have hx := h.bounded he' n
  have hy := h.bounded he' pde
  have hh {Z' : Set FoldManifolds.E} := omission_lower (p := P) (Z := Z') hs.2 h.radius.1 hn hx
  refine raw_estimates hc hH hd hD (delay_nonneg P he.1.le) (rankRate_nonneg P s n)
    (hh hy (h.retains he' n) (h.omission he' hn)) (h₃ e he' s hs n hn)
    (hh hz (h.retains he' n) ((h.core ha).omission h.radius.1 hn)) ?_ ?_
  · exact (hd_triangle (p := p) hs.2 hx hy Z).trans (add_le_add_right (h₅ e he s hs.2) _)
  have hu := (h.intrinsic_lower ha he' hs (h₄ e he)).trans (hd_triangle (p := p) hs.2 hy hx Z)
  rw [hd_comm p s (tube P pde _)] at hu
  exact hu

end FoldManifolds
