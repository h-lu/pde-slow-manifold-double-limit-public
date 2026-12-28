module
public import Solution.Observed.Times
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing the same comparison at all ranks and levels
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
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}
variable {c₀ : ℕ → ℝ}
variable {q : PreparedModel p} {z₀ : Corridor q} {j₀ : PathBounds z₀} {B₀ R₀ : ℝ}

structure ObservedFamily (p : Data) (S : Family) (a r s : ℝ) (e : ℝ) : Prop where
  start : ∀ n, ObservedStart p n e (S.A e) (S.crit n) (S.m e n)
  origin : Anchored p S e (S.m e pde)
  hom : ∃ D, Homogeneous p e D (past p e) (S.endA e) (S.A e)
  graph : ∃ D, EntryGraph p pde e D (S.crit pde) (S.m e pde)
  levels : ∀ α ∈ Icc 0 p.ρ, ∃ u, ObservedLevel p S e α a r s u

namespace FixedPaths
variable (h : FixedPaths j₀ B₀ R₀ S)
include h

theorem observed_levels (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ObservedStart (chosen p B₀ R₀) n e
      (S.A e) (S.crit n) (S.m e n)) :
    ∃ r > 0, ∃ s > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
      ObservedFamily (chosen p B₀ R₀) S (4*j₀.a) r s e := by
  obtain ⟨c,_,C₀,hC,hg⟩ := h.passage.local_graph
  obtain ⟨D,_,hh⟩ := h.passage.selection.2.2
  obtain ⟨D₀,hD,hd⟩ := j₀.stage.local_bound
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 (R₀/4) from
    Ioc_mem_nhdsGT (by linarith [h.radius.1])).and (tiny_mul (C₀+1) hD)).exists
  have hc := j₀.stage.gains.2.2.1
  have h' : 0 < C₀+1 := by linarith
  refine ⟨r,hr.1,offsetGain z₀ j₀.c j₀.H*(C₀+1),mul_pos hc h',?_⟩
  filter_upwards [hb,Ioc_mem_nhdsGT h.small,Ioc_mem_nhdsGT j₀.time]
    with e hs he he'
  obtain ⟨hm,ha⟩ := hh e he
  refine ⟨hs,(ha pde).1,⟨D,hm⟩,⟨C₀,(hg _ he pde).2⟩,?_⟩
  intro α hα
  have h₀ : ‖(0:W)‖ ≤ R₀/4 := by rw [norm_zero]; linarith [h.radius.1]
  have href (n : ℕ) := (ha n).1.reference (hg _ he n).2 (h.physical he n) h.radius.1 hα
  have hi := (div_le_iff₀ he.1).mp (h.hit_age he h₀ hα pde)
  rw [mul_comm _ e] at hi
  refine ⟨_,(href pde).1,hi,?_⟩
  intro n w hw
  have hw' := hw.trans hr.2
  obtain ⟨hl,hg'⟩ := hg e he n
  obtain ⟨v,hv,hd'⟩ := (h.physical he n).observed hl hg' h.radius.1 hw' hα
  refine ⟨v,_,hv,hd',?_,?_⟩
  · exact (j₀.small _ he').2.1.trans ((div_le_div_of_nonneg_right
      (by linarith [j₀.age] : 3*j₀.a ≤ 4*j₀.a) he.1.le).trans (h.hit_age he hw' hα n))
  rw [← (href n).2.unique (href pde).2]
  exact h.hit_gain he hw' hl hg' hC hα hd ((mul_le_mul_of_nonneg_left hw h'.le).trans hr'.le)

end FixedPaths


end FoldManifolds

