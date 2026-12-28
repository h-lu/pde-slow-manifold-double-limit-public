module
public import Solution.Inlet.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intrinsic arc and reached-set upper bounds at the top order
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

theorem rankRate_J (hh : 1/2 < p.h) (hB : 0 < p.B) (hs : s < p.h)
    (he : e ∈ Ioc (0:ℝ) 1) :
    rankRate p s (J p e) ≤ (p.B*(p.h-s))⁻¹ * delay p e := by
  have hb := mul_pos hB (sub_pos.mpr hs)
  have hp := he.1
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (J_lower p e)
    (sub_nonpos.mpr hs.le)).trans ?_
  rw [← Real.exp_mul,show p.B/e*(s-p.h) = -(p.B*(p.h-s)/e) by ring,Real.exp_neg]
  have hk := div_pos hb hp
  have hd : p.B*(p.h-s)/e ≤ Real.exp (p.B*(p.h-s)/e) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (inv_anti₀ hk hd).trans ?_
  rw [inv_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (delay_linear hh (Ioc_subset_Icc_self he)) (inv_pos.mpr hb).le

structure UpperComparison (p : Data) (S : Family) (s c C : ℝ) : Prop where
  pos : 0 < c
  large : 0 < C
  rank : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, 0 < n → ∀ i,
    c*rankRate p s n ≤ rankError p S s e n i ∧
    rankError p S s e n i ≤ C*rankRate p s n ∧
    c*rankRate p s n ≤ totalError p S s e n i
  reached : ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    totalError p S s e n .fromEntry ≤ totalError p S s e n .arcs
  arcs : ∀ e ∈ Ioc 0 S.ε₀, totalError p S s e pde .arcs ≤ C*delay p e ∧
    ∀ n, 0 < n → totalError p S s e n .arcs ≤ C*(delay p e+rankRate p s n)
  weak : ∀ e ∈ Ioc 0 S.ε₀, s < p.h →
    totalError p S s e pde .whole ≤ C*delay p e
  finite : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, 0 < n →
    totalError p S s e n .whole ≤ C*(delay p e+rankRate p s n)

theorem Paired.arc_rates (h : Paired p S) (hs : s ≤ p.h)
    (hc : ∀ n, ∀ e ∈ Ioc 0 S.ε₀, healthy (reached p n (S.m e n))) :
    ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀,
      totalError p S s e pde .arcs ≤ C*delay p e ∧
      ∀ n, totalError p S s e n .arcs ≤ rankError p S s e n .arcs + C*delay p e := by
  obtain ⟨C,hC,hp⟩ := h
  refine ⟨C,hC,fun e he => ?_⟩
  have hh := mul_nonneg hC.le (delay_nonneg p he.1.le)
  refine ⟨matched_le hh (fun w hw => ?_),fun n => ?_⟩
  · rw [clip_pde]
    exact (hp e he _ _ ⟨clip_pde _,hw⟩).ordered_le hs
  · refine matched_le (add_nonneg (matched_nonneg _ _ _ _ _) hh) (fun w hw => ?_)
    obtain ⟨B,hB⟩ := arcs_bounded hs (hc n e he) (hc pde e he)
    exact ((hp e he _ _ ⟨clip_pde _,hw⟩).post hs (hB _ hw)).trans
      (add_le_add (ordered_le_matched hs (hc n e he) (hc pde e he) hw) le_rfl)

end FoldManifolds

