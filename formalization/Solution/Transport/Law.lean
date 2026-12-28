module
public import Solution.Transport.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation law for the chart on the enlarged cylinder
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n : ℕ} {e t E₀ M K b C : ℝ}
  {m : Frame} {k : Critical} {x : D} {A : ℝ → ℝ}

def withLabels (p : Data) (e : ℝ) (m : Frame) : Frame :=
  {m with lab := movingLabel p e m}

theorem Construction.withLabels (hc : Construction p n e A k m) :
    Construction p n e A k (FoldManifolds.withLabels p e m) := hc

theorem RowTransport.propagates (hr : RowTransport p n e m x)
    (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e)
    (hc : Construction p n e A k m) :
    Propagates p n e (withLabels p e m) x := by
  have hp := hc.2 x ⟨hr.observe,hr.label⟩
  refine ⟨hr.start hp he.le,hr.continuous hp hh hb he,?_,?_⟩
  · intro t ht
    refine ⟨hr.retained hp he.le ht,hr.norm hp he.le ht,hr.low_eq hp he.le ht,?_⟩
    intro j hj hn
    have hd := hr.high_eq hp he.le ht hj
    change high p e (movingLabel p e m x t) j = _ ∧ _
    simp only [withLabels,hd,true_and]
    exact hr.rows t ht j hj hn
  · obtain ⟨Y,hY,_,hl⟩ := hp.2.2.2
    have hu := (observation_mem hh hb he
      (right_mem_Icc.mpr (hr.observe.1.trans hr.observe.2))).2
    apply (hY.restrict le_rfl hr.observe.2 hu).congr_path
    intro s hs
    have hm := hr.mem hp he.le hs
    exact hp.forward_value (hc.2 _ hm) ⟨hs.1,hs.2.trans hu⟩ (hr.low_eq hp he.le hs)
      (fun _ hj _ => hr.high_eq hp he.le hs hj) hl (observation_mem hh hb he hm.1)

theorem CutDomain.propagates (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hs : OneStep p n e E₀ M) (hm : cutLip p l b C*M ≤ μ p (J p e)/2)
    (hc : Construction p n e A k m) (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :
    Propagates p n e (withLabels p e m) x :=
  (h.transport he hs hm hc hx).propagates h.order h.entry he.1 hc


end FoldManifolds

