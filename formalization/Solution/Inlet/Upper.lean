module
public import Solution.Inlet.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All upper rates, with the complete strong-order chart treated separately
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

theorem weak_factor (hh : 1/2 < p.h) (hB : 0 < p.B) (hs : s ≤ p.h)
    (he : e ∈ Ioc (0:ℝ) 1) (hn : 0 < n) :
    rankRate p s (J p e) ≤ (1+|(p.B*(p.h-s))⁻¹|)*(delay p e+rankRate p s n) := by
  have h₁ := delay_nonneg p he.1.le
  rcases hs.eq_or_lt with rfl|hs'
  · simp only [rankRate_top]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left h₁)
  have hi := rankRate_J hh hB hs' he
  exact hi.trans (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    (le_add_of_nonneg_right (rankRate_pos p s hn).le) h₁ (by positivity))

theorem PairedPaths.upper (h : PairedPaths j₀ B₀ R₀ S) (hB : 0 < B₀)
    (hs : s ∈ Icc (-p.h) p.h) :
    ∃ c C, UpperComparison (chosen p B₀ R₀) S s c C := by
  let p' := chosen p B₀ R₀
  have hB' : 0 < p'.B := hB
  have hs' : s ≤ p'.h := hs.2
  have hr : 0 < p'.r := h.radius.1
  have hb : 0 < p'.b := q.domain.entry
  have hh : 1/2 < p'.h := q.domain.order
  have ht := h.sectionA
  have hz := ht.1.1.healthy hb hr pde
  obtain ⟨D,hD,h₁⟩ := h.rank_upper
  obtain ⟨E,hE,h₂⟩ := h.pair.arc_rates hs' (fun n _ he => (h.bounded he n).2)
  let M := 1+|(p'.B*(p'.h-s))⁻¹|
  let L := lowAllowance z R₀
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := lowAllowance_pos z h.radius.1
  let C := D+E+L*M
  have hc : 0 < C := by unfold C; positivity
  have hd : D ≤ C := by unfold C; linarith [mul_pos hL hM]
  have he' : E ≤ C := by unfold C; linarith [mul_pos hL hM]
  have h₃ (e) (he : e ∈ Ioc 0 S.ε₀) (n) :
      totalError p' S s e n .fromEntry ≤ totalError p' S s e n .arcs :=
    hd_le_matched hs' (h.bounded he n).2 hz
  have he₁ (e) (he : e ∈ Ioc 0 S.ε₀) : e ∈ Ioc (0:ℝ) 1 :=
    ⟨he.1,he.2.trans (by linarith [ht.1.1.2.1.2])⟩
  have hw (e) (he : e ∈ Ioc 0 S.ε₀) :
      totalError p' S s e pde .whole ≤ L*rankRate p' s (J p' e)+E*delay p' e :=
    (hd_triangle hs' (h.bounded he pde).1 (h.bounded he pde).2 _).trans
      (add_le_add (h.low_distance he hs pde) ((h₃ _ he _).trans (h₂ _ he).1))
  refine ⟨omissionConstant p' s,C,omissionConstant_pos hr s,hc,fun e he n hn i => ?_,
    h₃,fun e he => ?_,fun e he hlt => ?_,fun e he n hn => ?_⟩
  · have hl := ht.rank_lower hb hr hs' he hn i
    exact ⟨hl.1,(h₁ e he s hs n hn i).trans (mul_le_mul_of_nonneg_right hd
      (rankRate_pos p' _ hn).le),hl.2⟩
  · have hv := h₂ e he
    have h₀ := delay_nonneg p' he.1.le
    refine ⟨hv.1.trans (mul_le_mul_of_nonneg_right he' h₀),fun n hn =>
      (hv.2 n).trans ?_⟩
    rw [mul_add,add_comm (C*_)]
    exact add_le_add ((h₁ e he s hs n hn _).trans
      (mul_le_mul_of_nonneg_right hd (rankRate_pos p' _ hn).le))
      (mul_le_mul_of_nonneg_right he' h₀)
  · refine (hw e he).trans ?_
    have hi : rankRate p' s (J p' e) ≤ M*delay p' e :=
      (rankRate_J hh hB' hlt (he₁ e he)).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (delay_nonneg _ he.1.le))
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hi hL.le,mul_nonneg hD.le (delay_nonneg p' he.1.le)]
  · have hi : rankRate p' s (J p' e) ≤ M*(delay p' e+rankRate p' s n) :=
      weak_factor hh hB' hs' (he₁ e he) hn
    refine (hd_triangle hs' (h.bounded he n).1 (h.bounded he pde).1 _).trans
      ((add_le_add (h₁ e he s hs n hn .whole) (hw e he)).trans ?_)
    unfold C
    linarith only [mul_le_mul_of_nonneg_left hi hL.le,mul_nonneg hD.le (delay_nonneg p' he.1.le),
      mul_nonneg hE.le (rankRate_pos p' s hn).le]

end FoldManifolds
