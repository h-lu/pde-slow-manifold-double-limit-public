module
public import Solution.Prefix.Construction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact centered remainder and its uniform value estimate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n N : ℕ} {e E₀ M i : ℝ} {A : ℝ → ℝ} {k : Critical}
  {m : Frame} {x : D}

theorem Prescription.increments (h : Prescription p n e m x) :
    Increments p n e x.fst (high p e x.snd) (m.start (low p e x.snd)) (m.inc x) :=
  h.1

theorem Prescription.centered (h : Prescription p n e m x) :
    HasSum (FoldManifolds.centered x.fst (high p e x.snd) (m.inc x))
      (m.ψ x - meanPath p e x.fst - m.start (low p e x.snd) x.fst - pt 0 (high p e x.snd)) :=
  h.2.2.1

theorem Prescription.sum (h : Prescription p n e m x) :
    m.ψ x - meanPath p e x.fst =
      atObservation x.fst (high p e x.snd) (m.start (low p e x.snd)) (m.inc x) := by
  rw [atObservation,h.centered.tsum_eq]
  abel

theorem Prescription.tail (h : Prescription p n e m x) (hw : clip n x.snd = x.snd)
    (hN : 0 < N) :
    remainder p n e m N x =
      ∑' j, FoldManifolds.centered x.fst (high p e x.snd) (m.inc x) (j+N) := by
  unfold remainder base
  rw [hw,show par x.fst x.snd = x from rfl]
  change m.ψ x - meanPath p e x.fst - prefixPath p e m x N x.fst - _ = _
  rw [h.sum]
  exact atObservation_tail hN h.centered.summable _

theorem Construction.columns (hc : Construction p n e A k m) (hs : OneStep p n e E₀ M)
    (hx : x ∈ cylinder n (horizon p e) (2*p.r)) (ht : x.fst ∈ stepInterval p e) :
    ColumnControl p E₀ (high p e x.snd) (centered x.fst (high p e x.snd) (m.inc x)) :=
  hs.columns hx.1 ht hx.2 (hc.1 _ (low_mem hx.2 _ _) (low_idem _ _ _)).1 (hc.2 _ hx).increments

theorem Construction.tail_value (hc : Construction p n e A k m) (hs : OneStep p n e E₀ M)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (hb : 0 < p.b) (he : 0 < e) (hE : 0 ≤ E₀)
    (hx : x ∈ cylinder n (horizon p e) (2*p.r)) (hN : J p e ≤ N)
    (hi : i ∈ Icc (-p.h) p.h) :
    ‖obs p i (remainder p n e m N x)‖ ≤ E₀ * sumLoss p *
      (N:ℝ)^(i-p.h-deltaH p) * ‖high p e x.snd‖ := by
  have hN' := (J_pos p e).trans_le hN
  rw [(hc.2 _ hx).tail hx.2.1 hN']
  exact (hc.columns hs hx (observation_mem hh hb he hx.1)).tail hh hL hE hN' hi

theorem Prescription.finite (h : Prescription p n e m x) (hn : 0 < n)
    (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :
    m.ψ x = meanPath p e x.fst + prefixPath p e m x n x.fst := by
  let v := high p e x.snd
  have hv : P n v = v := by
    apply P_eq_iff.mpr
    exact fun j hj => high_inactive hx.2 (fun ht => hj ht.2)
  have h₀ (j : ℕ) : FoldManifolds.centered x.fst v (m.inc x) (j+n) = 0 := by
    have hk : ¬(J p e ≤ j+n ∧ keeps n (j+n)) := by
      simp [keeps,pde,hn.ne']
    have hy := h.increments (j+n)
    rw [ite_eq_right hk] at hy
    have he : pt 0 0 = 0 := rfl
    simp [FoldManifolds.centered,hy,v,high_inactive hx.2 hk,he]
  have hu := atObservation_tail hn h.centered.summable (m.start (low p e x.snd))
  rw [← h.sum] at hu
  change m.ψ x - meanPath p e x.fst - prefixPath p e m x n x.fst - pt 0 (v - P n v) =
    ∑' j, FoldManifolds.centered x.fst v (m.inc x) (j+n) at hu
  have he : pt 0 0 = 0 := rfl
  simp only [hv,sub_self,he,sub_zero,h₀,tsum_zero,sub_eq_zero] at hu
  exact (sub_eq_iff_eq_add'.mp hu)


end FoldManifolds

