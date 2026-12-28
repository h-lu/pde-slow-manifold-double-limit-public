module
public import Solution.FixedChart.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembly of the actual stop times, inverse and lifted convergence
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}

structure FixedEntrance (p : Data) (l : ℕ) (K b C M H₀ a T c δ : ℝ) (S : Family) : Prop extends
    FixedCharts p l K b C M H₀ a T c δ S where
  graphs : ∃ L > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ n, EntranceReady p n e L (S.crit n) (S.m e n).ψ

namespace ChartPlan
variable (q : ChartPlan p C₀)
  (hq : FixedCharts {p with r := r} l K b C M H₀ q.c q.M c δ (q.family r E κ raw))
include hq

theorem band_axis (hE : E ≤ q.E) (he : e ∈ Ioc 0 E) (n : ℕ) (ht : t ∈ Icc 0 (q.endL e)) :
    ((q.family r E κ raw).m e n).ψ (par t 0) =
      pt (flat (q.A e t)) (flat (clock p e t)) :=
  q.through e ⟨he.1,he.2.trans hE⟩ r hq.root.radius n _ (hq.entrances n) _
    ((hq.start e he).2.2 n).1.construction t ht

theorem band_origin (hE : E ≤ q.E) (e : ℝ) (he : e ∈ Ioc 0 E) (n : ℕ) :
    ((q.family r E κ raw).m e n).ψ (par 0 0) =
      pt (flat (ai p e)) (flat p.b) := by
  have hh := q.anchor e ⟨he.1,he.2.trans hE⟩
  have ht : 0 < q.endL e := hh.prepared.2.2.2.2.1.trans hh.larger.1
  rw [q.band_axis hq hE he n (left_mem_Icc.mpr ht.le),hh.prepared.2.2.1,
    clock,mul_zero,sub_zero]

end ChartPlan

theorem BandPlan.crossing (q : BandPlan p l n K b C M e H N E₀ S)
    (hu : Traverses p n e c (S.m e n).ψ) (hc : 0 < c)
    (hm : ∀ x ∈ cylinder n (horizon p e) (2*p.r), Propagates p n e (S.m e n) x)
    (g : W → W) : CrossingChart p n e c (stoppedFrame p (S.m e n) g) := by
  refine ⟨fun _ hw => hu.at_exit hw,fun _ hw =>
    (hu.at_exit hw).duration_smooth hc hw ?_,?_,rfl⟩
  · intro x hx
    exact q.smooth_lift (jetDomain_mem q.force.order q.force.entry q.chain.parameter.1
      ⟨hx.1,by linarith [hx.2,norm_nonneg x.snd]⟩)
  · intro x hx
    have hi := (hu.at_exit hx.1).time
    exact hm x ⟨⟨hx.2.1,hx.2.2.trans hi.2.le⟩,hx.1.1,by
      linarith [hx.1.2,norm_nonneg x.snd]⟩



theorem PricedCharts.local_passage (q : PricedCharts p l K b C M H₀ a T d δ S)
    (he : e ∈ Ioc 0 S.ε₀) (hc : 0 < c)
    (hu : Traverses p n e c (S.m e n).ψ) (g : W → W) :
    LocalPassage p n e c (stoppedFrame p (S.m e n) g) := by
  have ht := ((q.start _ he).2.2 n).1.transport
  have h₁ := (q.plan _ he n).crossing hu hc ht g
  obtain ⟨hg,hb⟩ := (q.recovery he n).embedding
  refine h₁.passage q.force.toCutDomain he.1.le hc hg
    (bandChartCost_pos _ _ _ _ _ _ _ _ _).le hb (fun w hw =>
      (q.plan _ he n).entrance_regular (x := par 0 w) ?_)
  exact ((q.plan _ he n).entrance_mem (show ‖w‖ < 2*p.r by linarith [hw.2,q.root.radius])).1

theorem FixedEntrance.complete (q : FixedEntrance p l K b C M H₀ a T d δ S)
    (hc : 0 < c)
    (hu : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, Traverses p n e c (S.m e n).ψ)
    (hz : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ t ∈ Icc 0 (S.endA e),
      (S.m e n).ψ (par t 0) = pt (flat (S.A e t)) (flat (clock p e t))) :
    ∃ g, PassageFamily p K (stoppedFamily p S g) := by
  obtain ⟨L,hL,hg⟩ := q.graphs
  choose! g hG using fun e he n => stopped_entrance (m := S.m e n) (hg e he n) (hu e he n)
  let Y := stoppedFamily p S g
  have hp (e : ℝ) (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
      LocalPassage p n e c (Y.m e n) := q.local_passage he hc (hu e he n) (g e n)
  refine ⟨g,⟨q.core,stopped_envelope q.envelope g,a,q.cpos,fun e he => ?_⟩,
    ⟨c,hc,L,hL,fun e he n => ⟨hp e he n,hG e he n⟩⟩,fun e he =>
      q.fixed he hc (fun _ => rfl) (hp e he)⟩
  have h₀ := (q.start e he).2.1
  exact ⟨h₀,fun n => ⟨(hp e he n).anchor q.root.radius
    ⟨h₀.2.2.2.2.1.le,h₀.2.2.2.2.2.1.le⟩ h₀.2.2.2.1 (hz _ he n),
    stopped_construction ((q.start _ he).2.2 n).1.construction (g e n)⟩⟩

theorem ChartPlan.fixed_stopped {r E C₀ : ℝ} {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw}
    (q : ChartPlan p C₀)
    (hq : FixedEntrance {p with r := r} l K b C M H₀ q.c q.M d δ (q.family r E κ raw))
    (hE : E ≤ q.E) (hc : 0 < c)
    (hu : ∀ e ∈ Ioc 0 E, ∀ n,
      Traverses {p with r := r} n e c ((q.family r E κ raw).m e n).ψ) :
    ∃ g, PassageFamily {p with r := r} K
      (stoppedFamily {p with r := r} (q.family r E κ raw) g) := by
  refine hq.complete hc hu ?_
  intro e he n t ht
  have h₀ := q.anchor _ ⟨he.1,he.2.trans hE⟩
  exact q.band_axis hq.toFixedCharts hE he n ⟨ht.1,ht.2.trans h₀.larger.1.le⟩



end FoldManifolds
