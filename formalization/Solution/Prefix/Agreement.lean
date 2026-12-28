module
public import Solution.Prefix.Isolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agreement of arbitrary finite trials with the chosen prefixes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {d : Bounds} {k : Critical} {w : W}
  {e η τ a : ℝ} {A : ℝ → ℝ} {m m' : Frame} {x : D} {Z Z' Y : Path}

theorem Mixed.change_path (h : Mixed p n e τ j a Z Y) (hz : EqOn Z Z' (stepInterval p e)) :
    Mixed p n e τ j a Z' Y := by
  obtain ⟨h₁,h₂,F,G,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨h₁,h₂,F,G,h₃,h₄,h₅,fun t ht => ?_⟩
  rw [← hz ht]
  exact h₆ t ht

theorem Trial.starter (h : Trial p n e η A m) (hg : FrozenGraph p n d k)
    (hb : 0 < p.b) (hη : EntranceGap p d η) : Starter p n e A k m := by
  intro w hw hl
  obtain ⟨hz,hs,hc,he,_⟩ := h.1 w hw hl
  exact ⟨hz,pt_ext (sub_eq_iff_eq_add.mp (hg.isolated hb hη hw hc he)) hs⟩

theorem Starter.agree (h : Starter p n e A k m) (h' : Starter p n e A k m')
    (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ) (hd : 0 < p.d) (he : 0 ≤ e)
    (hw : w ∈ ballN n (2*p.r)) (hl : low p e w = w) :
    EqOn (m.start w) (m'.start w) (stepInterval p e) := by
  obtain ⟨hz,hz'⟩ := h _ hw hl
  obtain ⟨hy,hy'⟩ := h' _ hw hl
  exact Extended.unique hh hL hχ hd he hz hy (hz'.trans hy'.symm)

theorem Trial.prefix_agree (h : Trial p n e η A m) (hn : 0 < n)
    (hx : x ∈ cylinder n (horizon p e) (2*p.r)) (h' : Prescription p n e m' x)
    (hz : EqOn (m.start (low p e x.snd)) (m'.start (low p e x.snd)) (stepInterval p e))
    (j : ℕ) : EqOn (prefixPath p e m x j) (prefixPath p e m' x j) (stepInterval p e) := by
  change EqOn (partialPath _ _ _) (partialPath _ _ _) _
  induction j with
  | zero => simpa only [partialPath_zero] using hz
  | succ j ih =>
    rw [partialPath_succ,partialPath_succ]
    have hy := (h.2 x hx).1 j
    have hy' := h'.increments j
    have hi : j ∈ Ico (J p e) n ↔ J p e ≤ j ∧ keeps n j := by
      simp [keeps,pde,hn.ne']
    simp only [hi] at hy
    by_cases hj : J p e ≤ j ∧ keeps n j
    · rw [ite_eq_left hj] at hy hy'
      intro t ht
      exact congrArg₂ (· + ·) (ih ht) (hy'.2.1 _ (hy.change_path ih) ht)
    · rw [ite_eq_right hj] at hy hy'
      rwa [hy,hy',add_zero,add_zero]



structure SamePrefixes (p : Data) (n : ℕ) (e : ℝ) (m m' : Frame) : Prop where
  start : ∀ w ∈ ballN n (2*p.r), low p e w = w →
    EqOn (m.start w) (m'.start w) (stepInterval p e)
  ψ : EqOn m.ψ m'.ψ (cylinder n (horizon p e) (2*p.r))
  path : ∀ x ∈ cylinder n (horizon p e) (2*p.r), ∀ j,
    EqOn (prefixPath p e m x j) (prefixPath p e m' x j) (stepInterval p e)

theorem Trial.agree (h : Trial p n e η A m) (hn : 0 < n)
    (h' : Construction p n e A k m') (hg : FrozenGraph p n d k)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ) (hd : 0 < p.d) (he : 0 < e)
    (hb : 0 < p.b) (hη : EntranceGap p d η) :
    SamePrefixes p n e m m' := by
  have hs (w : W) (hw : w ∈ ballN n (2*p.r)) (hl : low p e w = w) :=
    (h.starter hg hb hη).agree h'.1 hh hL hχ hd he.le hw hl
  have hp (x : D) (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :=
    h.prefix_agree hn hx (h'.2 _ hx) (hs _ (low_mem hx.2 _ _) (low_idem _ _ _))
  refine ⟨hs,?_,hp⟩
  intro x hx
  rw [(h.2 x hx).2.1,(h'.2 x hx).finite hn hx,hp x hx n (observation_mem hh hb he hx.1)]
  rfl


end FoldManifolds
