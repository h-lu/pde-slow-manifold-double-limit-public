module
public import Solution.Point.Whole
public import Solution.Attraction.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One family with common path bounds at every rank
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

theorem PassageFamily.local_passage (h : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀)
    (n : ℕ) : ∃ c, LocalPassage p n e c (S.m e n) := by
  obtain ⟨_,_,_,_,hh⟩ := h.local_graph
  exact ⟨_,(hh _ he n).1⟩

theorem PassageFamily.bounded (h : PassageFamily p K S) (hr : 0 < p.r)
    (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    healthy (manifold p n (S.m e n)) ∧ healthy (reached p n (S.m e n)) := by
  obtain ⟨_,hl⟩ := h.local_passage he n
  obtain ⟨_,hk,_,_,hB,_⟩ := h.fixed e he
  exact hl.healthy hr hk (hB n).2

def modelInput (q : PreparedModel p) (B₀ R₀ : ℝ) :=
  inputAllowance (chosen p B₀ R₀) q.l q.b q.C

structure ControlledPaths (j₀ : PathBounds z) (B₀ R₀ : ℝ) (S : Family) : Prop extends
    Tracked q B₀ R₀ S where
  inputs : ∀ e ∈ Ioc 0 S.ε₀, RankInput (chosen p B₀ R₀) (modelInput q B₀ R₀) e (S.m e)
  paths : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, j₀.Chart R₀ e n (S.m e n)

theorem Tracked.control (h : Tracked q B₀ R₀ S) (hr : j₀.Room B₀ R₀) :
    ∀ᶠ E₀ in 𝓝[>] (0:ℝ), ControlledPaths j₀ B₀ R₀ (S.narrow E₀) := by
  obtain ⟨W,hw,hs,hS⟩ := h.original
  obtain ⟨a,T,δ,W',g,hg,rfl⟩ := hw.charts
  filter_upwards [eventually_smaller (j₀.steps a),Ioc_mem_nhdsGT hs.1] with E₀ he hE
  refine ⟨h.narrow hE,?_,?_⟩
  · intro e h'
    have hi : e ∈ Ioc 0 W'.ε₀ := Ioc_subset_Ioc_right (hE.2.trans hs.2) h'
    rw [hS]
    have hc := hg.comparison_input hi
    exact ⟨hc.cost,fun n => ⟨(hc.labels n).changed⟩,hc.start,hc.large⟩
  · intro e h' n
    have hi : e ∈ Ioc 0 W'.ε₀ := Ioc_subset_Ioc_right (hE.2.trans hs.2) h'
    rw [hS]
    exact hg.control hr hi (he _ h') n

namespace ControlledPaths
variable (h : ControlledPaths j₀ B₀ R₀ S)
include h

theorem narrow (hE : E₀ ∈ Ioc 0 S.ε₀) : ControlledPaths j₀ B₀ R₀ (S.narrow E₀) :=
  ⟨h.toTracked.narrow hE,fun _ he => h.inputs _ (Ioc_subset_Ioc_right hE.2 he),
    fun _ he => h.paths _ (Ioc_subset_Ioc_right hE.2 he)⟩

theorem small : 0 < S.ε₀ := h.passage.selection.1.2.1.1

theorem price : 1 ≤ modelInput q B₀ R₀ := (h.inputs _ ⟨h.small,le_rfl⟩).cost

theorem stopped (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    ChartStop (chosen p B₀ R₀) n e j₀.a (endFactor z) (S.m e n) :=
  ⟨h.passage.local_passage he n,fun w hw => by
    obtain ⟨hi,hh,ha⟩ := (h.paths _ he n).ends w hw
    exact ⟨hi,hh,ha⟩⟩

theorem bounded (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    healthy (manifold (chosen p B₀ R₀) n (S.m e n)) ∧
    healthy (reached (chosen p B₀ R₀) n (S.m e n)) :=
  h.passage.bounded h.radius.1 he n

theorem inlet_pair (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) (hw : ‖w₀‖ < R₀)
    (hs : s ∈ Icc (-p.h) p.h) :
    ∃ u u', FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e n pde
      (entranceOrbit (S.m e n) (clip n w₀)) (entranceOrbit (S.m e pde) w₀)
      ((S.m e n).stop (par 0 (clip n w₀))) u ((S.m e pde).stop (par 0 w₀)) u'
      s (modelInput q B₀ R₀ * rankRate p s n) := by
  have hw₁ := clip_mem_ballN n hw
  have hw₂ : w₀ ∈ ballN pde R₀ := ⟨clip_pde _,hw⟩
  obtain ⟨u,hu⟩ := (h.paths e he n).arcs _ hw₁
  obtain ⟨u',hu'⟩ := (h.paths e he pde).arcs _ hw₂
  obtain ⟨_,h₁⟩ := h.passage.local_passage he n
  obtain ⟨_,h₂⟩ := h.passage.local_passage he pde
  refine ⟨u,u',hu,hu',hu.toMovingFields,hu'.toMovingFields,.top n,hs,?_,Or.inr ⟨hn,?_⟩⟩
  · rw [h₁.start_value hw₁,h₂.start_value hw₂]
    exact (h.inputs e he).start n hn _ hw s hs
  · exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (show s-p.h-2 ≤ s-p.h by linarith)).trans
      (le_mul_of_one_le_left (rankRate_nonneg _ _ _) h.price)

end ControlledPaths


end FoldManifolds
