module
public import Solution.Budgeted.Charts
public import Solution.Rank.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eligibility of the actual finite charts for the given cost tests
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

theorem BandPlan.trial (q : BandPlan p l n K b C M e H N E₀ S)
    (hm : Construction p n e (S.A e) (S.crit n) (S.m e n))
    (hd : RootDomain p δ) (hk : EntranceData p n (S.crit n)) (hn : 0 < n)
    (hη : rootLip p * (2*p.r) ≤ η) :
    Trial p n e η (S.A e) (S.m e n) := by
  refine hm.trial hd hk hn hη (fun w hw hl t ht => (q.base w hw hl t ht).1) ?_
  intro x hx j _
  exact q.remainder_smooth (jetDomain_mem q.force.order q.force.entry q.chain.parameter.1
    (show x ∈ timeBox 0 (horizon p e) (2*p.r) from ⟨hx.1,hx.2.2⟩)) j

structure TestedCharts (p : Data) (l : ℕ) (K b C M H a T C₀ δ : ℝ) (S : Family) : Prop where
  small : S.ε₀ ∈ Ioo 0 (1/16)
  cpos : 0 < a
  mpos : 0 < T
  exponent : 0 < S.C₀
  force : ForceJets p l K b C M
  root : RootDomain p δ
  entrances : ∀ n, EntranceData p n (S.crit n)
  gap : ∀ e ∈ Ioc 0 S.ε₀, SeedGap p e (forceLip p l b C)
  start : ∀ e ∈ Ioc 0 S.ε₀, Separated p S.C₀ e ∧
    Homogeneous p e a (past p e) (S.endA e) (S.A e) ∧
    ∀ n, BuiltChart p n e (Real.exp (S.C₀/e)) T (S.crit n) (S.A e) (S.m e n) ∧
      RegularStart p n e (S.A e) (S.crit n) (S.m e n)
  plan : ∀ e ∈ Ioc 0 S.ε₀, ∀ n,
    BandPlan p l n K b C M e H (bandSize S.C₀ e) (Real.exp (mixedExponent p l b C/e)) S
  room : ∀ e ∈ Ioc 0 S.ε₀, 2 * Real.exp (C₀/e) ≤ Real.exp (S.C₀/e)
  tested : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, 0 < n → ∀ m ≥ n,
    PrefixCost p n e (Real.exp (C₀/e)) (S.m e n) (S.m e m)

theorem Homogeneous.test_orbit (h : Homogeneous p e c (past p e) t A)
    : entryRoot p e (A 0) ∧
    (∀ s ∈ Icc (past p e) 0, HasDerivAt A (p.R.f (A s,clock p e s,e)) s) := by
  obtain ⟨hu,_,ha,_,ht,_,hs⟩ := h
  rw [ha]
  exact ⟨Classical.epsilon_spec hu.exists,
    fun s h => (hs s (Icc_subset_Icc_right ht.le h)).1⟩

end FoldManifolds

