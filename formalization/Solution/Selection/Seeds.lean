module
public import Solution.Reduced.Core
public import Solution.Transport.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Starting and transporting the chart using only the entrance part of the frozen graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {K b C C₀ M e t u Y : ℝ} {k : Critical} {d : Bounds}
  {m : Frame} {A : ℝ → ℝ}

structure EntranceData (p : Data) (n : ℕ) (k : Critical) : Prop where
  base : U k (flat p.b) = flat (ub p)
  elliptic : ∀ w ∈ ballN n (2*p.r), Elliptic p n (U k (atBase p w)) (atBase p w)
  smooth : ∀ w ∈ ballN n (2*p.r), ContDiffAt ℝ 1 (U k) (atBase p w)

theorem FrozenGraph.data (h : FrozenGraph p n d k) : EntranceData p n k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hr,hb,hs⟩ := h
  exact ⟨hb,fun _ hw => (hr _ (retained_atBase hw p) (hs _ hw).1).2.1,fun _ hw => (hs _ hw).2.2⟩

theorem SectionGraph.data (h : SectionGraph p Y n d k) : EntranceData p n k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hr,hb,hs⟩ := h
  exact ⟨hb,fun _ hw => (hr _ (retained_atBase hw p) (hs _ hw).1).2.1,fun _ hw => (hs _ hw).2.2⟩

theorem EntranceData.seed (h : EntranceData p n k) {w : W} (hw : w ∈ ballN n (2*p.r))
    (e : ℝ) (A : ℝ → ℝ) : fluc n (FoldManifolds.seed p e A k w) := by
  have h₁ : P n (U k (atBase p w)) = U k (atBase p w) := (h.elliptic _ hw).2.1.1
  refine ⟨⟨?_,?_⟩,ext_zero_apply w⟩
  · simp only [FoldManifolds.seed,pt_fst,P_add,h₁,P_flat]
  · simp only [FoldManifolds.seed,pt_snd,← ext_clip,hw.1]

theorem CutDomain.start_at (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hg : EntranceData p n k) (A : ℝ → ℝ) :
    Starter p n e A k (initFrame p n e A k) :=
  fun _ hw _ => (Classical.epsilon_spec (h.full_interval he (hg.seed hw e A))).symm

theorem Starter.base_path (hs : Starter p n e A k m) (hg : EntranceData p n k)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hr : 0 < p.r)
    (hu : u ∈ stepInterval p e) (ho : ScalarOrbit p e (past p e) u A)
    (ha : ∀ t ∈ Icc (past p e) u, |A t| ≤ p.d) :
    EqOn (m.start 0) (scalarLift A) (Icc (past p e) u) := by
  obtain ⟨h₁,h₂⟩ := hs 0 (zero_mem_ballN _ (by positivity)) (clip_zero _)
  apply Extended.unique h.order h.length h.cutoff h.scale he.1.le
    (h₁.restrict le_rfl hu.1 hu.2) (ho.extended h he hu ha n)
  rw [h₂,atBase,vOf,ext_zero,add_zero,hg.base,scalarLift]
  have ht : flat (A (past p e) - ub p) = flat (A (past p e)) - flat (ub p) :=
    flatLI.map_sub _ _
  rw [ht,add_sub_cancel]

theorem Construction.anchor_path (hc : Construction p n e A k m) (hg : EntranceData p n k)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hr : 0 < p.r)
    (hu : u ∈ Icc 0 (horizon p e)) (ho : ScalarOrbit p e (past p e) u A)
    (ha : ∀ t ∈ Icc (past p e) u, |A t| ≤ p.d) (ht : t ∈ Icc 0 u) :
    m.ψ (par t 0) = pt (flat (A t)) (flat (clock p e t)) := by
  have hs := hc.1.base_path hg h he hr (observation_mem h.order h.entry he.1 hu) ho ha
  have hp := hc.2 (par t 0) ⟨⟨ht.1,ht.2.trans hu.2⟩,zero_mem_ballN _ (by positivity)⟩
  rw [hp.zero,hs ⟨(past_bounds p h.order e).2.le.trans ht.1,ht.2⟩,
    meanPath,scalarLift,pt_add,zero_add,add_zero]


end FoldManifolds
