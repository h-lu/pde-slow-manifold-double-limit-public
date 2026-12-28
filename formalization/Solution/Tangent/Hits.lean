module
public import Solution.Tangent.Lift
public import Solution.Limits.Strong
public import Solution.Tangent.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First hits at every level from the true physical entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {S : Family} {n : ℕ} {m : Frame} {w : W} {k : Critical}
  {α e c C l t u : ℝ} {φ : ℝ → ℝ} {Y : Path}

theorem First.unique (h : First φ l t α) (h' : First φ l u α) : t = u := by
  rcases lt_trichotomy t u with hlt|he|hgt
  · exact False.elim ((h'.2.2 t ⟨h.1,hlt⟩).ne h.2.1)
  · exact he
  · exact False.elim ((h.2.2 u ⟨h'.1,hgt⟩).ne h'.2.1)

theorem exists_first (h : ContinuousOn φ (Icc l u)) (h₀ : φ l < α) (hu : α ≤ φ u)
    (hlu : l ≤ u) : ∃ t ∈ Ioc l u, First φ l t α := by
  let V := {t | t ∈ Icc l u ∧ α ≤ φ t}
  have hc : IsClosed V := isClosed_Icc.isClosed_le (continuousOn_const (c := α)) h
  have hV : IsCompact V := isCompact_Icc.of_isClosed_subset hc fun _ ht => ht.1
  obtain ⟨t,ht,hm⟩ := hV.exists_isLeast ⟨u,⟨hlu,le_rfl⟩,hu⟩
  have hp : l < t := lt_of_le_of_ne ht.1.1 fun hlt => by
    subst t
    exact not_lt.mpr ht.2 h₀
  refine ⟨t, ⟨hp,ht.1.2⟩,hp.le,?_,fun s hs => lt_of_not_ge fun hs' =>
    hs.2.not_ge (hm (show s ∈ V from ⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,hs'⟩))⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hp.le (h.mono (Icc_subset_Icc_right ht.1.2))
    (show α ∈ Icc (φ l) (φ t) from ⟨h₀.le,ht.2⟩)
  have hst := le_antisymm hs.2 (hm (show s ∈ V from ⟨⟨hs.1,hs.2.trans ht.1.2⟩,he.ge⟩))
  exact hst ▸ he

def hitTime (φ : ℝ → ℝ) (α : ℝ) := Classical.epsilon fun t => First φ 0 t α

theorem first_hitTime (h : ContinuousOn φ (Icc 0 u)) (h₀ : φ 0 < α) (hu : α ≤ φ u)
    (hp : 0 ≤ u) : hitTime φ α ∈ Ioc 0 u ∧ First φ 0 (hitTime φ α) α := by
  obtain ⟨t,ht,hf⟩ := exists_first h h₀ hu hp
  have hhit : First φ 0 (hitTime φ α) α := Classical.epsilon_spec (show ∃ v, First φ 0 v α from ⟨t,hf⟩)
  exact ⟨hhit.unique hf ▸ ht,hhit⟩

theorem Stop.hit (h : Stop p n e 0 u Y) (ha : α ∈ Icc 0 p.ρ) (h₀ : aMean (Y 0) < 0) :
    hitTime (aMean ∘ Y) α ∈ Ioc 0 u ∧ First (aMean ∘ Y) 0 (hitTime (aMean ∘ Y) α) α := by
  obtain ⟨F,hF,_⟩ := h.1.1
  exact first_hitTime (aMeanCL.continuous.comp_continuousOn hF.2.1) (h₀.trans_le ha.1)
    (ha.2.trans_eq h.2.2.1.symm) hF.1

def hitFrame (m : Frame) : Frame :=
  { m with hit := fun z => hitTime (aMean ∘ orbit m (par 0 (m.inverse z))) }

def hitFamily (S : Family) : Family :=
  { S with m := fun e n => hitFrame (S.m e n) }

theorem LocalPassage.in_cylinder (h : LocalPassage p n e c m) {x : D}
    (hx : x ∈ domain p n m.τ) : x ∈ cylinder n (horizon p e) (2*p.r) := by
  have hτ := (h.2.2.2.1 _ hx.1).2.2.2.1
  exact ⟨⟨hx.2.1,hx.2.2.trans hτ.le⟩,hx.1.1,by linarith [hx.1.2, norm_nonneg x.snd]⟩

theorem LocalPassage.in_strip (h : LocalPassage p n e c m) {x : D}
    (hx : x ∈ domain p n m.τ) : x ∈ strip (horizon p e) (2*p.r) :=
  ⟨(h.in_cylinder hx).1,(h.in_cylinder hx).2.2⟩

theorem physical_hits {A : ℝ → ℝ} (hr : 0 < p.r) (hl : LocalPassage p n e c m)
    (hg : EntryGraph p n e C k m) (hc : Construction p n e A k m)
    {K : ℝ} (hk : Controlled K (lift n m.ψ) (strip (horizon p e) (2*p.r))) :
    Physical p n (hitFrame m) := by
  intro w hw α ha
  have hz := hg.1 (clip_mem_ballN n (show ‖w‖ < p.r/2 by linarith))
  obtain ⟨hw',he,_⟩ := hg.2.2.2.2.2.1 _ hz
  let x := entryCoord n m w
  have hx : x ∈ domain p n m.τ := hl.entrance_mem hw'
  have ho : orbit m x 0 = m.ψ x := by
    have ht := (hl.2.2.2.2 x hx).2.2.1.1
    exact congrArg (fun z => m.ψ (par 0 z)) ht
  have hs : Stop p n e 0 (m.stop x) (orbit m x) := (hl.2.2.2.2 x hx).2.2.2.2.1
  have h₀ : aMean (orbit m x 0) < 0 := by
    rw [ho]
    exact (hl.2.2.2.1 _ hw').2.2.2.2.1
  obtain ⟨ht,hf⟩ := hs.hit ha h₀
  have hy := (hl.2.2.2.2 x hx).2.2.2.2.2.1 (show hitTime (aMean ∘ orbit m x) α ∈
    Icc x.fst (m.stop x) from ⟨ht.1.le,ht.2⟩)
  refine ⟨hw',he,?_,ht.1,ht.2,hf,hy,hk.adjoined (hl.in_strip hy) hy.1.1⟩
  refine pt_ext rfl ?_
  have hmean : (m.ψ x).snd 0 = p.b := by
    simpa [clock,x,entryCoord,bMean] using (hc.2 x (hl.in_cylinder hx)).mean
  change (m.ψ x).snd = vOf p.b (clip n w)
  rw [← vOf_decompose (m.ψ x).snd,hmean]
  exact congrArg (vOf p.b) he


theorem PartA.hitFamily (h : PartA p S) : PartA p (FoldManifolds.hitFamily S) := h
theorem SectionA.hitFamily (h : SectionA p C S) : SectionA p C (FoldManifolds.hitFamily S) := h
theorem PartB.hitFamily (h : PartB p S) : PartB p (FoldManifolds.hitFamily S) := h

theorem PartA.physical_hits (h : PartA p S) (hr : 0 < p.r) :
    ∀ e ∈ Ioc 0 S.ε₀, ∀ n, Physical p n ((FoldManifolds.hitFamily S).m e n) := by
  obtain ⟨_,_,_,_,hs⟩ := h.2.2.2.1
  obtain ⟨_,_,ha⟩ := h.1.2.2
  intro e he n
  obtain ⟨_,_,hk⟩ := h.2.2.2.2 e he
  exact FoldManifolds.physical_hits hr (hs e he n).1 (hs e he n).2
    ((ha e he).2 n).2 (hk.2.1.1 n)

theorem SectionA.physical_hits (h : SectionA p C S) (hr : 0 < p.r) :
    ∀ e ∈ Ioc 0 S.ε₀, ∀ n, Physical p n ((FoldManifolds.hitFamily S).m e n) := by
  obtain ⟨_,_,_,_,hs⟩ := h.2.2.2.1
  obtain ⟨_,_,ha⟩ := h.1.2.2
  intro e he n
  obtain ⟨_,_,hk⟩ := h.2.2.2.2 e he
  exact FoldManifolds.physical_hits hr (hs e he n).1 (hs e he n).2
    ((ha e he).2 n).2 (hk.2.1.1 n)

theorem PartA.scores (h : PartA p S) (hr : 0 < p.r) :
    ScoreBounds p (FoldManifolds.hitFamily S) := scores_of_physical (h.physical_hits hr)

theorem SectionA.scores (h : SectionA p C S) (hr : 0 < p.r) :
    ScoreBounds p (FoldManifolds.hitFamily S) := scores_of_physical (h.physical_hits hr)


end FoldManifolds
