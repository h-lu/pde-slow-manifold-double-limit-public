module
public import Solution.FixedRank.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One tested exponent for every construction bound, including the PDE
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

namespace TestedCharts
variable (q : TestedCharts p l K b C M H a T C₀ δ S)
include q

theorem rank (hs : RootStability p d R) (he : e ∈ Ioc 0 S.ε₀) :
    ∃ F, BandRank p l K b C M e H (bandSize S.C₀ e) d R S F := by
  choose F hF using fun n => (q.plan _ he n).wide.band_jets (q.plan _ he n).base.smooth q.force
    (q.plan _ he n).chain
  have g := (q.plan _ he 0).chain
  exact ⟨F,q.force,hs,g,g.test,q.entrances,fun n =>
    ((q.start _ he).2.2 n).1.construction.1,hF⟩

theorem envelope (hs : RootStability p d R) : Envelope p S := by
  refine ⟨q.exponent,T,q.mpos,fun e he => ⟨(q.start e he).1,fun n => ?_⟩⟩
  obtain ⟨F,hF⟩ := q.rank hs he
  have h₀ := (Real.exp_pos (C₀/e)).le
  exact ⟨hF.tested_start (q.plan e he) h₀ (q.room _ he) (q.tested _ he) n,
    ((q.start e he).2.2 n).1.steps,
    hF.tested_tail (q.plan e he) h₀ (q.room _ he) (q.tested _ he) n,
    hF.tested_comparison (q.plan e he) (q.room _ he) (q.tested _ he) n⟩

theorem uniform_limits (hs : RootStability p d R) (he : e ∈ Ioc 0 S.ε₀)
    (hu : U < 2*p.r) :
    TendstoUniformlyOn (lifted S e) (lifted S e pde) atTop (strip (horizon p e) U) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (lifted S e n)) (fderiv ℝ (lifted S e pde))
        atTop (strip (horizon p e) U) := by
  obtain ⟨F,hF⟩ := q.rank hs he
  exact ⟨hF.full_value (q.plan e he) hu,hF.full_derivative (q.plan e he) hu⟩

end TestedCharts

structure PricedCharts (p : Data) (l : ℕ) (K b C M H a T C₀ δ : ℝ) (S : Family) : Prop
    extends TestedCharts p l K b C M H a T C₀ δ S where
  stability : ∃ d R, RootStability p d R

namespace PricedCharts
variable (q : PricedCharts p l K b C M H a T C₀ δ S)
include q

theorem envelope : Envelope p S := by
  obtain ⟨_,_,hs⟩ := q.stability
  exact q.toTestedCharts.envelope hs

theorem initial : StartingCharts p a T S :=
  ⟨q.small,q.cpos,q.mpos,q.exponent,fun e he =>
    ⟨(q.start e he).1,(q.start e he).2.1,fun n =>
      ⟨((q.start e he).2.2 n).1,((q.start e he).2.2 n).2,
        (q.envelope.2.choose_spec.2 e he |>.2 n).1⟩⟩⟩

theorem tail (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    TailBounds p n e (Real.exp (S.C₀/e)) (S.m e n) :=
  (q.envelope.2.choose_spec.2 e he |>.2 n).2.2.1

end PricedCharts

end FoldManifolds

