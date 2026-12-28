module
public import Solution.TurnTime.Fields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time displacement at the positive terminal section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

namespace FixedPaths
variable (h : FixedPaths j₀ p.B R₀ S)
    (he : e ∈ Ioc 0 S.ε₀)
    (hb : HeatFamily (chosen p p.B R₀) l q.K b C M δ N e H S)
    (hr : HighRank (chosen p p.B R₀) (d*2) U)
    (hf : FootMatch (chosen p p.B R₀) S n m d e a P u u₀ w₀)
include h he hb hr hf

theorem end_slip :
    z.c*e * |(S.m e n).τ u-hitMoment S e m w₀ p.ρ| ≤
      lateDistance (chosen p p.B R₀) l b C M N e (U e) j₀.a
        (1/(n:ℝ)^d+‖u-foot p S e m w₀‖) := by
  have hu : u ∈ ballN n R₀ := ⟨clip_low hf.base.ge hf.base.low,hf.base.left⟩
  obtain ⟨_,_,_,_,hg⟩ := h.passage.local_graph
  have hl := (hg e he n).1
  have ht := (hl.at_low hu hf.base.low).2
  obtain ⟨_,hs⟩ := (h.paths e he n).arcs _ hu
  rw [ht] at hs
  have hρ := q.block.tests.sections.2.1
  have ha := right_mem_Icc.mpr hρ.le
  obtain ⟨_,hv⟩ := h.launch he hf.mem m
  have hi := (h.physical he m).passage_time hf.mem ha
  have hw := h.hit_age he hf.mem ha m
  have h₀ : 4*j₀.a/e ≤ (S.m e n).τ u := le_trans
    (div_le_div_of_nonneg_right (by linarith [j₀.age]) he.1.le) hs.left.le
  have hx := hs.slip hv ⟨h₀,le_rfl⟩ ⟨hw,hi.1.2⟩ (hs.first.2.1.trans hi.2.symm)
  have hy := hl.time hu
  exact hx.trans (hb.end_fields h.passage he hr hρ ((h.inputs e he).labels m)
    hf ⟨le_min hy.1.le hi.1.1.le,(min_le_left _ _).trans hy.2.le⟩ (le_min h₀ hw))

end FixedPaths

end FoldManifolds

