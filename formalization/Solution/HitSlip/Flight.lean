module
public import Solution.HitSlip.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time difference from the earlier first hit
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

variable {d₀ : ℕ} {V₁ : ℝ → ℝ} {i : Test} {E₁ E₂ : ℝ} {w₂ : W}

theorem Flight.slip (h : Flight z a r D₀ ι e n Y t u)
    (h' : Flight z a r D₀ ι e m Z t' u')
    (hs : s ∈ Icc (4*a/e) t) (hs' : s' ∈ Icc (4*a/e) t')
    (hm : aMean (Y s) = aMean (Z s')) :
    z.c*e * |s-s'| ≤ ‖Y (min s s') - Z (min s s')‖ := by
  have hl : 3*a/e ≤ 4*a/e := div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le
  rcases le_total s s' with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub,min_eq_left hh]
    have hi := hs'.2.trans h'.exit.2.le
    have hv := h'.rise.gain (s := s) ⟨hl.trans hs.1,hh.trans hi⟩ ⟨hh,hi⟩
    simp only [Function.comp_apply] at hv
    rw [← hm] at hv
    exact hv.trans ((le_abs_self _).trans (aMean_difference _ _))
  rw [abs_of_nonneg (sub_nonneg.mpr hh),min_eq_right hh]
  have hi := hs.2.trans h.exit.2.le
  have hv := h.rise.gain (s := s') ⟨hl.trans hs'.1,hh.trans hi⟩ ⟨hh,hi⟩
  simp only [Function.comp_apply] at hv
  rw [hm] at hv
  exact hv.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact aMean_difference _ _))

theorem Physical.in_horizon (hp : Physical p n (hitFrame m₀))
    (hl : LocalPassage p n e c m₀) (hw : ‖w₀‖ ≤ p.r/4)
    (ha : α ∈ Icc 0 p.ρ) :
    flightTime n m₀ w₀ α ∈ Icc 0 (horizon p e) := by
  have hs := hp _ hw _ ha
  have ht := (hl.2.2.2.2 _ (hl.entrance_mem hs.1)).2.2.2.1
  exact ⟨hs.2.2.2.1.le,hs.2.2.2.2.1.trans ht.le⟩

end FoldManifolds

