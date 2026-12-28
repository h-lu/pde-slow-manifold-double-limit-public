module
public import Solution.Exit.Invariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completion of each chart by its two first times and its entrance inverse
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e c t u K b C M H N E₀ δ a T : ℝ} {f : Chart}
  {m : Frame} {S : Family} {x : D} {v w : W} {τ : W → ℝ}

def stoppedFrame (p : Data) (m : Frame) (g : W → W) : Frame :=
  let f := {m with τ := exitTime p m.ψ, inverse := g}
  hitFrame {f with stop := trueStop f}

def stoppedFamily (p : Data) (S : Family) (g : ℝ → ℕ → W → W) : Family :=
  {S with m := fun e n => stoppedFrame p (S.m e n) (g e n)}

theorem JetPlan.crossing (q : JetPlan p l n K b C M e H N E₀ S)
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

variable {d L : ℝ}

theorem EmbeddedCharts.local_passage (q : EmbeddedCharts p l K b C M a T d δ S)
    (he : e ∈ Ioc 0 S.ε₀) (hc : 0 < c)
    (hu : Traverses p n e c (S.m e n).ψ) (g : W → W) :
    LocalPassage p n e c (stoppedFrame p (S.m e n) g) := by
  have ht := ((q.start _ he).2.2 n).1.transport
  have h₁ := (q.plan he n).crossing hu hc ht g
  obtain ⟨hg,hb⟩ := (q.recovery he n).embedding
  refine h₁.passage q.force.toCutDomain he.1.le hc hg
    (chartCost_pos _ _ _ _ _ _ _ _ _).le hb (fun w hw =>
      (q.plan he n).entrance_regular (x := par 0 w) ?_)
  exact ((q.plan he n).entrance_mem (show ‖w‖ < 2*p.r by linarith [hw.2,q.root.radius])).1

theorem stopped_entrance {k : Critical} (h : EntranceReady p n e L k m.ψ)
    (hu : Traverses p n e c m.ψ) :
    ∃ g, EntryGraph p n e L k (stoppedFrame p m g) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,hg _ rfl rfl fun _ hw => Ioo_subset_Icc_self (hu.at_exit hw).time⟩

theorem stopped_envelope (h : Envelope p S) (g : ℝ → ℕ → W → W) :
    Envelope p (stoppedFamily p S g) := h

theorem stopped_construction {k : Critical} {A : ℝ → ℝ}
    (h : Construction p n e A k m) (g : W → W) :
    Construction p n e A k (stoppedFrame p m g) := h


end FoldManifolds
