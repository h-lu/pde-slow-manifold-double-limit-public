module
public import Solution.Raw.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage in the exact format of the prescribed-entrance theorem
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

namespace RawSeries
variable (h : RawSeries j₀ R₀ δ M C S)
include h

theorem core (ha : q.branch.A ≤ q.block.Y) : Core {p with r := R₀} S :=
  q.series.local_core ha p.B h.radius h.crit h.size

theorem path (he : e ∈ Ioc 0 S.ε₀) (hw : w₀ ∈ ballN n R₀) :
    ∃ u, Flight z j₀.a j₀.r j₀.D₀ j₀.width e n (rawPath (S.raw e n) w₀)
      ((S.raw e n).exit w₀) u := by
  rw [h.raw]
  exact (h.times _ he).1.arcs ((h.times _ he).1.big hw)

theorem anchor (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    (S.raw e n).exit 0 = S.endA e ∧
    ∀ t ∈ Icc 0 (S.endA e), rawPath (S.raw e n) 0 t =
      pt (flat (S.A e t)) (flat (clock p e t)) := by
  rw [h.raw]
  exact (h.times _ he).1.anchor (h.times _ he).2 n

theorem passage (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    RawPassage {p with r := R₀} S e n := by
  obtain ⟨g,ha⟩ := h.times e he
  unfold RawPassage
  rw [h.raw,h.crit]
  refine ⟨g.healthy_tube n,(g.anchor ha n).1,(g.anchor ha n).2,fun w hw => ?_,fun hn => ?_⟩
  · exact ⟨g.starts (g.big hw),(g.fixed hw).time.1,g.stops hw,
      fun _ hx => g.hit hw hx,fun _ ht => g.clock_value hw ht⟩
  exact ⟨(g.finite hn).1,g.invariant _,fun _ hw => g.regular hn hw,(g.finite hn).2⟩

theorem passage_all :
    ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, Homogeneous {p with r := R₀} e C 0 (S.endA e) (S.A e) ∧
      ∀ n, RawPassage {p with r := R₀} S e n :=
  ⟨C,h.positive,fun _ he => ⟨(h.times _ he).2.hom,h.passage he⟩⟩

end RawSeries

def prescribedData (p : Data) := {p with χ := 0, d := 0, B := 0}

theorem Part83.unused (h : Part83 p S) : Part83 (prescribedData p) S := by
  obtain ⟨ha,hb,hc,hd,C,hC,he⟩ := h
  refine ⟨ha,hb,hc,hd,C,hC,fun e hi => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := he e hi
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩

theorem raw_result_of_models
    (hp : ∀ {p : Data} (q : PreparedModel p), q.branch.A ≤ q.block.Y →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S, Part83 {p with r := r} S) : Theorem8_3 := by
  intro h L hh hL R hR
  obtain ⟨χ,hχ⟩ := exists_Cutoff
  obtain ⟨D,hD⟩ := (prepared_models hh hL hR hχ).exists
  filter_upwards [hD] with s hs
  obtain ⟨q,hq⟩ := hs
  filter_upwards [hp q hq] with r hr
  obtain ⟨S,hS⟩ := hr
  exact ⟨S,hS.unused⟩

end FoldManifolds
