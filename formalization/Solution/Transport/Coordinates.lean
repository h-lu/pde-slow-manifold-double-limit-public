module
public import Solution.Transport.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retained coordinates and continuity of the transported labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e t : ℝ} {m : Frame} {x : D}

namespace RowTransport

variable (h : RowTransport p n e m x) (hp : Prescription p n e m x)
include h hp

theorem dominated (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) (j : ℕ) :
    |movingRow p e m x t j| ≤ |x.snd j| := by
  rw [movingRow]
  split
  next hj =>
    by_cases hn : keeps n (j+1)
    · have h₁ := (h.rows t ht _ hj hn).1
      have h₂ := mul_nonneg (mul_nonneg he (μ_nonneg p (j+1))) (sub_nonneg.mpr ht.1)
      rw [high_active hj,ext_succ] at h₁
      exact h₁.trans (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith)))
    · have hm := hp.increments (j+1)
      rw [ite_eq_right (fun ha => hn ha.2)] at hm
      rw [hm,Pi.zero_apply]
      exact (abs_nonneg _ : (0:ℝ) ≤ |x.snd j|) |>.trans' (le_of_eq (abs_zero))
  · exact le_rfl

theorem apply (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) (j : ℕ) :
    movingLabel p e m x t j = movingRow p e m x t j := by
  refine pack_apply ((lp.memℓp x.snd).mono' fun k => ?_) j
  simpa only [Real.norm_eq_abs] using h.dominated hp he ht k

theorem retained (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) :
    clip n (movingLabel p e m x t) = movingLabel p e m x t := by
  apply eq_of_coords
  intro j
  rw [clip_apply]
  split
  · rfl
  next hn =>
    have hu := congrArg (fun w : W => w j) h.label.1
    simp only [clip_apply,ite_eq_right hn] at hu
    have hb := h.dominated hp he ht j
    rw [← hu,abs_zero] at hb
    rw [h.apply hp he ht,abs_nonpos_iff.mp hb]

theorem norm (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) :
    ‖movingLabel p e m x t‖ ≤ ‖x.snd‖ :=
  norm_le_of_coords fun j => by rw [h.apply hp he ht]; exact h.dominated hp he ht j

theorem mem (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) :
    par t (movingLabel p e m x t) ∈ cylinder n (horizon p e) (2*p.r) :=
  ⟨⟨h.observe.1.trans ht.1,ht.2⟩,h.retained hp he ht,(h.norm hp he ht).trans_lt h.label.2⟩

theorem low_eq (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) :
    low p e (movingLabel p e m x t) = low p e x.snd := by
  apply eq_of_coords
  intro j
  rw [low,clip_apply,clip_apply]
  split
  next hj =>
    have hh : ¬J p e ≤ j+1 := by have := J_pos p e; unfold keeps pde at hj; omega
    rw [h.apply hp he ht,movingRow,ite_eq_right hh]
  · rfl

theorem high_eq (he : 0 ≤ e) (ht : t ∈ moveTimes p e x) (hj : J p e ≤ j) :
    high p e (movingLabel p e m x t) j = (m.inc x j t).snd j := by
  rw [high_active hj]
  cases j with
  | zero => exact ((J_pos p e).not_ge hj).elim
  | succ j => rw [ext_succ,h.apply hp he ht,movingRow,ite_eq_left hj]

theorem start (he : 0 ≤ e) : movingLabel p e m x x.fst = x.snd := by
  have ht : x.fst ∈ moveTimes p e x := left_mem_Icc.mpr h.observe.2
  apply eq_of_coords
  intro j
  rw [h.apply hp he ht,movingRow]
  split
  next hj =>
    by_cases hn : keeps n (j+1)
    · have hm := hp.increments (j+1)
      rw [ite_eq_left ⟨hj,hn⟩] at hm
      exact hm.1.1.trans (by rw [high_active hj,ext_succ])
    · have hu := congrArg (fun w : W => w j) h.label.1
      simp only [clip_apply,ite_eq_right hn] at hu
      have hm := hp.increments (j+1)
      rw [ite_eq_right (fun ha => hn ha.2)] at hm
      rw [hm]; exact hu
  · rfl

theorem continuous (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e) :
    ContinuousOn (movingLabel p e m x) (moveTimes p e x) := by
  apply continuousOn_pack x.snd (fun _ ht => h.dominated hp he.le ht)
  intro j
  by_cases hj : J p e ≤ j+1
  · simp only [movingRow,ite_eq_left hj]
    have hm := hp.increments (j+1)
    split at hm
    · exact hm.1.continuous_row.mono fun _ ht =>
        observation_mem hh hb he ⟨h.observe.1.trans ht.1,ht.2⟩
    · rw [hm]; exact continuousOn_const
  · simp only [movingRow,ite_eq_right hj]; exact continuousOn_const

end RowTransport


end FoldManifolds

