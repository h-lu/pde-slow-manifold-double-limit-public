module
public import Solution.Exit.Fixed
public import Solution.Dynamics.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first intersection of the transported label with the exit section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e c t u K b C M H N E₀ δ a T : ℝ} {f : Chart}
  {m : Frame} {S : Family} {x : D} {v w : W} {τ : W → ℝ}

def stopTest (m : Frame) (x : D) (t : ℝ) := t-m.τ (m.lab x t)
def trueStop (m : Frame) (x : D) := Classical.epsilon fun t => First (stopTest m x) x.fst t 0

theorem exists_first_closed {a b γ : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h₀ : f a ≤ γ) (h₁ : γ ≤ f b) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, First f a t γ := by
  rcases h₀.eq_or_lt with he|hl
  · exact ⟨a,left_mem_Icc.mpr hab,le_rfl,he,fun _ h => False.elim (not_lt.mpr h.1 h.2)⟩
  obtain ⟨t,ht,hf⟩ := exists_first hc hl h₁ hab
  exact ⟨t,Ioc_subset_Icc_self ht,hf⟩

theorem Propagates.label_mem (h : Propagates p n e m x) (hw : x.snd ∈ ballN n p.r)
    (ht : t ∈ Icc x.fst (horizon p e)) : m.lab x t ∈ ballN n p.r := by
  have hi := h.2.2.1 t ht
  exact ⟨hi.1,hi.2.1.trans_lt hw.2⟩

theorem Propagates.orbit_start (h : Propagates p n e m x) : orbit m x x.fst = m.ψ x := by
  rw [orbit,Function.comp_apply,coord,h.1]
  rfl

structure CrossingChart (p : Data) (n : ℕ) (e c : ℝ) (m : Frame) : Prop where
  exit : ∀ w ∈ ballN n p.r, FixedExit p e c m.ψ w (m.τ w)
  regular : ∀ w ∈ ballN n p.r, ContDiffAt ℝ 1 (duration n m.τ) w
  motion : ∀ x ∈ domain p n m.τ, Propagates p n e m x
  stop : m.stop = trueStop m

namespace CrossingChart
variable (q : CrossingChart p n e c m)
include q

theorem horizontal (hx : x ∈ domain p n m.τ) : x.fst < horizon p e :=
  hx.2.2.trans_lt (q.exit _ hx.1).time.2

theorem continuous (hx : x ∈ domain p n m.τ) :
    ContinuousOn (stopTest m x) (Icc x.fst (horizon p e)) := by
  have h := q.motion x hx
  have hh : ContinuousOn (duration n m.τ ∘ m.lab x) (Icc x.fst (horizon p e)) :=
    fun t ht => ((q.regular _ (h.label_mem hx.1 ht)).continuousAt.comp_continuousWithinAt
      (h.2.1 t ht))
  refine (continuous_id'.continuousOn.sub hh).congr ?_
  intro t ht
  simp only [Pi.sub_apply,Function.comp_apply,duration,(h.label_mem hx.1 ht).1,stopTest]

theorem first (hx : x ∈ domain p n m.τ) :
    m.stop x ∈ Ico x.fst (horizon p e) ∧ First (stopTest m x) x.fst (m.stop x) 0 := by
  have h := q.motion x hx
  have hm := q.horizontal hx
  have h₀ : stopTest m x x.fst ≤ 0 := by rw [stopTest,h.1]; exact sub_nonpos.mpr hx.2.2
  have h₁ : 0 < stopTest m x (horizon p e) := sub_pos.mpr
    (q.exit _ (h.label_mem hx.1 (right_mem_Icc.mpr hm.le))).time.2
  obtain ⟨t,ht,hf⟩ := exists_first_closed (q.continuous hx) h₀ h₁.le hm.le
  have he : First (stopTest m x) x.fst (m.stop x) 0 := by
    rw [q.stop]
    exact Classical.epsilon_spec (show ∃ s, First (stopTest m x) x.fst s 0 from ⟨t,hf⟩)
  refine ⟨⟨he.1,?_⟩,he⟩
  rw [he.unique hf]
  exact lt_of_le_of_ne ht.2 (fun heq =>
    h₁.ne ((hf.2.1.symm).trans (congrArg (stopTest m x) heq)))

theorem maps (hx : x ∈ domain p n m.τ) :
    MapsTo (coord m x) (Icc x.fst (m.stop x)) (domain p n m.τ) := by
  obtain ⟨ht,hf⟩ := q.first hx
  intro s hs
  have hw := (q.motion _ hx).label_mem hx.1 (Icc_subset_Icc_right ht.2.le hs)
  refine ⟨hw,hx.2.1.trans hs.1,sub_nonpos.mp ?_⟩
  change stopTest m x s ≤ 0
  rcases hs.2.eq_or_lt with he|hl
  · exact he.symm ▸ hf.2.1.le
  · exact (hf.2.2 s ⟨hs.1,hl⟩).le

theorem last_label (hx : x ∈ domain p n m.τ) : m.lab x (m.stop x) ∈ ballN n p.r :=
  (q.motion _ hx).label_mem hx.1 (Ico_subset_Icc_self (q.first hx).1)

theorem terminal (hx : x ∈ domain p n m.τ) :
    m.stop x = m.τ (m.lab x (m.stop x)) := sub_eq_zero.mp (q.first hx).2.2.1

theorem first_physical (hx : x ∈ domain p n m.τ) :
    First (aMean ∘ orbit m x) x.fst (m.stop x) p.ρ := by
  have hf := (q.first hx).2
  refine ⟨hf.1,?_,fun s hs => ?_⟩
  · have h := (q.exit _ (q.last_label hx)).first.2.1
    rw [← q.terminal hx] at h
    exact h
  · have hw := (q.maps hx (Ico_subset_Icc_self hs)).1
    exact (q.exit _ hw).first.2.2 s ⟨hx.2.1.trans hs.1,sub_neg.mp (hf.2.2 _ hs)⟩

theorem inside (hx : x ∈ domain p n m.τ) :
    ‖(m.ψ x).fst‖ < p.d ∧ ‖Q (m.ψ x).snd‖ < p.d :=
  (q.exit _ hx.1).inside x.fst hx.2

theorem solution (h : CutDomain p l K b C) (he : 0 ≤ e) (hx : x ∈ domain p n m.τ) :
    Stop p n e x.fst (m.stop x) (orbit m x) :=
  (q.motion _ hx).stop h.order h.length he h.cutoff h.scale (q.first hx).1.2.le
    (q.first_physical hx) fun _ ht =>
      let hh := q.inside (q.maps hx ht)
      ⟨hh.1.le,hh.2.le⟩

end CrossingChart


end FoldManifolds
