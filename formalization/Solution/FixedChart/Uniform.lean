module
public import Solution.FixedChart.Endpoints
public import Solution.Traverse.Models
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control and convergence of the ambient charts with the prescribed B
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}
variable {H₀ c₀ c₁ : ℝ}

namespace PricedCharts
variable (q : PricedCharts p l K b C M H a T C₀ δ S)
include q

theorem small_loss (he : e ∈ Ioc 0 S.ε₀) :
    Real.exp (S.C₀/e) * logLoss p (J p e) ≤ e^10 :=
  ((q.start _ he).1.small q.exponent.le ⟨he.1,he.2.trans q.small.2.le⟩).1

theorem recovery (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    BandRecovery p l n K b C M e H (bandSize S.C₀ e) (Real.exp (S.C₀/e)) δ S :=
  ⟨⟨q.force,(q.plan e he n).chain,(Real.exp_pos _).le,((q.initial.start _ he).2.2 n).2.2,
    (q.plan e he n).wide⟩,q.root,((q.start e he).2.2 n).1.construction.1,q.entrances _,
    q.gap _ he,q.tail he n,(q.small_loss he).trans ((q.start _ he).1.small q.exponent.le
      ⟨he.1,he.2.trans q.small.2.le⟩).2⟩

theorem simultaneous (he : e ∈ Ioc 0 S.ε₀) :
    ∃ D > 0, ∀ n, Controlled D (lift n (S.m e n).ψ) (strip (horizon p e) (2*p.r)) ∧
      Embedded n (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) ∧
      BiLip D (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) :=
  ⟨_,bandChartCost_pos _ _ _ _ _ _ _ _ _,fun n =>
    ⟨(q.recovery he n).strip_control,(q.recovery he n).embedding⟩⟩

end PricedCharts

structure FixedCharts (p : Data) (l : ℕ) (K b C M H a T C₀ δ : ℝ) (S : Family) : Prop
    extends PricedCharts p l K b C M H a T C₀ δ S where
  large : PricedCharts (enlarged p) l K b C M H a T C₀ δ S
  core : SectionCore p K S
  larger_core : SectionCore (enlarged p) K S

namespace FixedCharts
variable (q : FixedCharts p l K b C M H a T C₀ δ S)
include q

theorem uniform (he : e ∈ Ioc 0 S.ε₀) :
    ∃ D > 0, UniformCharts (lifted S e) D (strip (horizon p e) (2*p.r)) ∧
      ∀ n, Embedded n (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) ∧
        BiLip D (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) := by
  obtain ⟨D,hD,hv⟩ := q.simultaneous he
  obtain ⟨_,_,hs⟩ := q.large.stability
  have ha : 2*p.r < 2*(enlarged p).r := by change _ < 2*(2*p.r); linarith [q.root.radius]
  obtain ⟨hf,hd⟩ := q.large.uniform_limits hs he ha
  exact ⟨D,hD,uniformCharts_of_deriv hD (fun n => (hv n).1) hf hd,fun n => (hv n).2⟩

end FixedCharts

theorem FixedCharts.fixed {Y : Family} {a' : ℝ}
    (q : FixedCharts p l K b C M H a T a' δ S)
    (he : e ∈ Ioc 0 S.ε₀) (hc : 0 < c)
    (hf : ∀ n, (Y.m e n).ψ = (S.m e n).ψ)
    (hp : ∀ n, LocalPassage p n e c (Y.m e n)) :
    FixedParameter p Y e := by
  obtain ⟨D,hD,hg,hu⟩ := q.uniform he
  have hh : lifted Y e = lifted S e := by ext1 n; rw [lifted,lifted,hf n]
  rw [← hh] at hg
  have hq : FirstFamily p e c D Y :=
    ⟨q.root.radius,q.root.sections.2.1,hc,hD,hg,hp⟩
  apply hq.fixed
  intro n
  rw [hf]
  exact hu n



end FoldManifolds

