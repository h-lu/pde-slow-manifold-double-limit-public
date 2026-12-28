module
public import Solution.JetSum.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute and square-sum data for the prefix induction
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

theorem activeHigh_lower (hi : i ≤ p.h) (n : ℕ) (e : ℝ) (x : D) :
    ‖lower p i (activeHigh p n e x)‖ ≤ ‖lower p i (ext x.snd)‖ := by
  apply norm_le_of_coords
  intro j
  rw [lower_coord p hi,lower_coord p hi,activeHigh_apply,high_eq,lp.coeFn_sub,
    Pi.sub_apply,P_apply,ext_clip,P_apply]
  split_ifs <;> simp <;> positivity

theorem direction_size (hi : i ≤ p.h) (n : ℕ) (e : ℝ) (x : D) (m r : ℕ)
    (hT : ‖lower p i (ext x.snd)‖ ≤ T) :
    SquareBound m r T (fun j => |lower p i (activeHigh p n e x) j|) :=
  (SquareBound.vector _ _ _).mono ((activeHigh_lower hi n e x).trans hT)
    (fun _ _ => ⟨abs_nonneg _,le_rfl⟩)

theorem high_size (hx : x ∈ wideSet p e) (n m r : ℕ) :
    SquareBound m r (2*p.r) (fun j => |activeHigh p n e x j|) :=
  (SquareBound.vector _ _ _).mono ((activeHigh_norm p n e x).trans hx.2.le)
    (fun _ _ => ⟨abs_nonneg _,le_rfl⟩)

def prefixJetCost (p : Data) (l : ℕ) (b C M H N E₀ : ℝ) :=
  2*(1+E₀+edgeCost p N+4*columnUniform p l b C M H)

def tailJetCost (p : Data) (l : ℕ) (b C M H N E₀ : ℝ) :=
  rowSumCost p * columnCost N * prefixJetCost p l b C M H N E₀ + 2*edgeCost p N

structure JetSize (p : Data) (l n : ℕ) (b C e i E₀ T : ℝ) (f : Frame)
    (F : ℕ → D → Path) (x u : D) : Prop where
  time : |u.fst| ≤ T
  past : pastCost p l b C e x.fst*|u.fst| ≤ T
  label : ‖lower p i (ext u.snd)‖ ≤ T
  starter : ∀ t ∈ stepInterval p e, pastWeight p e x.fst (J p e-1) t *
    ‖obs p i (shiftedColumn p n e f F x u (J p e) t)‖ ≤ E₀*T

structure JetStrip (p : Data) (l n : ℕ) (b C e i E₀ T : ℝ) (f : Frame)
    (F : ℕ → D → Path) (x u : D) : Prop extends JetSize p l n b C e i E₀ T f F x u where
  jets : PrefixJets p n e f F
  cost : 0 ≤ E₀
  domain : x ∈ wideSet p e
  buffer : p.b/(4*e) ≤ last p e-x.fst
  order : i ∈ Icc (-p.h) p.h

namespace JetStrip
variable (q : JetStrip p l n b C e i E₀ T f F x u)
  (g : ChainGate p l b C M e H N (2*p.r))
include q

theorem nn : 0 ≤ T := (abs_nonneg _).trans q.time

include g

theorem budget : T ≤ prefixJetCost p l b C M H N E₀*T := by
  refine le_mul_of_one_le_left q.nn ?_
  unfold prefixJetCost
  linarith only [q.cost,g.assembly.uniform,edgeCost_nn g.initial.length g.initial.entry g.initial.pos]

theorem budget_nn : 0 ≤ prefixJetCost p l b C M H N E₀*T := q.nn.trans (q.budget g)

theorem edge (h : CutDomain p l K b C) (hm : J p e ≤ m) (r : ℕ) (t : ℝ) :
    ‖edgeBlock p n e i f x u m r t‖ ≤ edgeCost p N*T*(m:ℝ)^(-deltaH p) :=
  g.edges h q.jets.wide q.domain q.buffer ((activeHigh_norm _ _ _ _).trans
    (q.domain.2.le.trans g.small)) q.time q.past q.order.2 hm t

theorem column (h : ForceJets p l K b C M) (hj : J p e ≤ j)
    (hp : JetBound p n e i f F x u j (prefixJetCost p l b C M H N E₀*T)) (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (columnCost N) (columnUniform p l b C M H)
      (prefixJetCost p l b C M H N E₀*T) |lower p i (activeHigh p n e u) j|
      |activeHigh p n e x j| 0 (jetRemainder p n e i f F x u j t) :=
  g.jet_column h q.jets q.domain q.order hj
    ((coord_le _ _).trans ((activeHigh_norm _ _ _ _).trans (q.domain.2.le.trans g.small)))
    (q.time.trans (q.budget g)) (q.past.trans (q.budget g))
    ((coord_le _ _).trans ((activeHigh_lower q.order.2 _ _ _).trans
      (q.label.trans (q.budget g)))) hp ht

end JetStrip

end FoldManifolds
