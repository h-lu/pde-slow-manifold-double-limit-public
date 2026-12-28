module
public import Solution.OrdersUp.Higher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher spatial energies along a complete starting path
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

structure LowStart (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical)
    (u : W) (Y : Path) : Prop where
  ep : e ∈ Ioc 0 p.b
  unit : e ≤ 1
  scalar : |A (past p e)| ≤ p.d
  branch : EntranceData p n κ
  room : u ∈ ballN n (2*p.r)
  finite : low p e u = u
  evolution : Extended p n e (past p e) (last p e) Y
  seed_at : Y (past p e) = seed p e A κ u

def startMass (p : Data) (l : ℕ) (b C δ e : ℝ) :=
  δ/2 + p.d + stepLength p e * forceBound p l b C

theorem Moderate.mass (h : ForceJets p l K b C M) (hB : 1 ≤ p.B) (δ : ℝ) :
    Moderate p (startMass p l b C δ) :=
  (Moderate.const hB (δ/2+p.d)).plus
    (Moderate.mul ((entry_frequency hB).length h) (Moderate.const hB (forceBound p l b C))) hB

theorem LowStart.size (a : LowStart p n e A κ u Y) (h : CutDomain p l K b C)
    (hd : RootDomain p δ) (ht : t ∈ stepInterval p e) : ‖Y t‖ ≤ startMass p l b C δ e := by
  have hf := (norm_nonneg _).trans (h.norm a.ep ht n 0)
  have hi := a.evolution.evolution.stability a.ep.1.le (le_refl (0:ℝ)) hf
    (fun s hs => by rw [zero_mul,add_zero]; exact h.norm a.ep hs n _) ht
  rw [zero_mul,Real.exp_zero,one_mul,a.seed_at] at hi
  exact hi.trans (add_le_add_left (hd.seed_size a.branch a.room a.scalar) _)

def HigherStart (p : Data) (d : ℕ) (U : ℝ → ℝ) :=
  ∀ {n e A κ u Y}, LowStart p n e A κ u Y → ∀ t ∈ stepInterval p e, UpPair p d (U e) (Y t)

def HigherForce (p : Data) (d : ℕ) (U : ℝ → ℝ) :=
  ∀ {n e A κ u Y}, LowStart p n e A κ u Y → ∀ t ∈ stepInterval p e,
    UpPair p d (U e) (cutForce p n e t (Y t))

theorem HigherStart.force (a : HigherStart p d U) (hu : Moderate p U)
    (h : CutDomain p l K b C) (hB : 1 ≤ p.B) :
    ∃ V, Moderate p V ∧ HigherForce p d V := by
  obtain ⟨m,H,hm,hH⟩ := h.up_budget d
  have hs := (Moderate.const hB 2).mul ((Moderate.const hB ((2*p.b)^2)).plus hu hB)
  refine ⟨_,(hs.plus hs hB).comp_cost hB m H (p.h+d),?_⟩
  intro n e A k u Y h₀ t ht
  have hv := (a h₀ t ht).cut h.cutoff (clock_le p h.order h₀.ep ht)
  exact hv.forcing h.order h.length h.alg (fieldRegion_box (h.mem h₀.ep ht _))
    hH hm ⟨h₀.ep.1,h₀.unit⟩ _

end FoldManifolds

