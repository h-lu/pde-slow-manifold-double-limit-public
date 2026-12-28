module
public import Solution.Budgeted.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivative control in a band with no lower bound on B beyond the finite tests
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

def bandTail (p : Data) (l : ℕ) (b C M H N E₀ : ℝ) :=
  rowSumCost p * N^36 * prefixJetCost p l b C M H N E₀ + 2*edgeCost p N

namespace JetStrip
variable (q : JetStrip p l n b C e i E₀ T f F x u)
  (g : BandChain p l b C M e H N (2*p.r))
include q g

theorem band_budget : T ≤ prefixJetCost p l b C M H N E₀*T := by
  refine le_mul_of_one_le_left q.nn ?_
  unfold prefixJetCost
  linarith only [q.cost,g.assembly.uniform,edgeCost_nn g.initial.length g.initial.entry g.initial.pos]

theorem band_budget_nn : 0 ≤ prefixJetCost p l b C M H N E₀*T := q.nn.trans (q.band_budget g)

theorem band_edge (h : CutDomain p l K b C) (hm : J p e ≤ m) (r : ℕ) (t : ℝ) :
    ‖edgeBlock p n e i f x u m r t‖ ≤ edgeCost p N*T*(m:ℝ)^(-deltaH p) :=
  g.edges h q.jets.wide q.domain q.buffer ((activeHigh_norm _ _ _ _).trans
    (q.domain.2.le.trans g.small)) q.time q.past q.order.2 hm t

theorem band_column (h : ForceJets p l K b C M) (hj : J p e ≤ j)
    (hp : JetBound p n e i f F x u j (prefixJetCost p l b C M H N E₀*T)) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (N^36) (columnUniform p l b C M H)
      (prefixJetCost p l b C M H N E₀*T) |lower p i (activeHigh p n e u) j|
      |activeHigh p n e x j| 0 (jetRemainder p n e i f F x u j t) :=
  g.jet_column h q.jets q.domain q.order hj
    ((coord_le _ _).trans ((activeHigh_norm _ _ _ _).trans (q.domain.2.le.trans g.small)))
    (q.time.trans (q.band_budget g)) (q.past.trans (q.band_budget g))
    ((coord_le _ _).trans ((activeHigh_lower q.order.2 _ _ _).trans
      (q.label.trans (q.band_budget g)))) hp ht

end JetStrip

end FoldManifolds

