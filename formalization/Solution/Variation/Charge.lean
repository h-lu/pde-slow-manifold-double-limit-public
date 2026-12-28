module
public import Solution.Variation.Estimate
public import Solution.Mixed.Nonlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating a linear feedback term from external forcing
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}

/-- Supremum and integrated row bounds for external forcing. -/
structure Charge (p : Data) (e : ℝ) (j : ℕ) (A B N : ℝ) (F : Path) : Prop where
  total : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ A
  fast : ∃ f, Area (past p e) (last p e) B f ∧
    ∀ t ∈ stepInterval p e, ∀ k, CloseFast p e j k → |(F t).fst k| ≤ f t
  slow : ∃ f, Area (past p e) (last p e) N f ∧
    ∀ t ∈ stepInterval p e, |(F t).snd j| ≤ f t

namespace Charge
variable {G : Path} {A' B' N' : ℝ} (h : Charge p e j A B N F)
include h

theorem mono (ha : A ≤ A') (hb : B ≤ B') (hn : N ≤ N') :
    Charge p e j A' B' N' F :=
  ⟨fun _ ht => (h.total _ ht).trans ha,h.fast.imp fun _ hf => ⟨hf.1.mono hb,hf.2⟩,
    h.slow.imp fun _ hf => ⟨hf.1.mono hn,hf.2⟩⟩

theorem add (g : Charge p e j A' B' N' G) (hu : past p e ≤ last p e) :
    Charge p e j (A+A') (B+B') (N+N') (F+G) := by
  obtain ⟨f,hf,hf'⟩ := h.fast
  obtain ⟨a,ha,ha'⟩ := g.fast
  obtain ⟨s,hs,hs'⟩ := h.slow
  obtain ⟨c,hc,hc'⟩ := g.slow
  refine ⟨fun t ht => (norm_add_le _ _).trans (add_le_add (h.total _ ht) (g.total _ ht)),
    ⟨_,hf.add ha hu,?_⟩,⟨_,hs.add hc hu,?_⟩⟩
  · intro t ht k hk
    rw [Pi.add_apply,WithLp.add_fst,lp.coeFn_add,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hf' _ ht k hk) (ha' _ ht k hk))
  · intro t ht
    rw [Pi.add_apply,WithLp.add_snd,lp.coeFn_add,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hs' _ ht) (hc' _ ht))

theorem congr (hg : EqOn F G (stepInterval p e)) : Charge p e j A B N G := by
  obtain ⟨f,hf,hf'⟩ := h.fast
  obtain ⟨s,hs,hs'⟩ := h.slow
  refine ⟨fun t ht => ?_,⟨_,hf,fun t ht => ?_⟩,⟨_,hs,fun t ht => ?_⟩⟩
  · rw [← hg ht]; exact h.total _ ht
  · rw [← hg ht]; exact hf' _ ht
  · rw [← hg ht]; exact hs' _ ht

omit h in
theorem of_norm {f : ℝ → ℝ} (ha : Area (past p e) (last p e) B f)
    (ht : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ A)
    (hf : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ f t) : Charge p e j A B B F :=
  ⟨ht,⟨_,ha,fun _ hr _ _ => (coord_le _ _).trans ((WithLp.norm_fst_le _ _).trans (hf _ hr))⟩,
    ⟨_,ha,fun _ hr => (coord_le _ _).trans ((WithLp.norm_snd_le _ _).trans (hf _ hr))⟩⟩

omit h in
theorem uniform (ha : 0 ≤ A) (hf : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ A) :
    Charge p e j A (timeSpan p e*A) (timeSpan p e*A) F :=
  of_norm (Area.constant ha _ _) hf hf

theorem drive (g : ResponseGate p e j L R H D) (hτ : τ ∈ stepInterval p e)
    (hc : Continuous G) (hx : X₀ = mixedInverse p e τ j x G) (hb : 0 ≤ b) (hm : b ≤ M)
    (hn : 0 ≤ N') (hi : |x| + N' ≤ D*M)
    (ha : A ≤ D*M) (hB : B ≤ D*(rowDecay p j*M+b))
    (hN : N ≤ N'+D*(rowDecay p j*M+b))
    (hs : ∀ t ∈ stepInterval p e, StepSource p e j L R (X₀ t) (G t - F t)) :
    ∃ af as₀, Drive p e j L R D τ x M N' b G X₀ af as₀ := by
  obtain ⟨f,hf,hf'⟩ := h.fast
  obtain ⟨s,hv,hv'⟩ := h.slow
  refine ⟨f,s,hτ,hc,hx,hb,hm,hn,hi,fun t ht => ?_,hf.mono hB,hv.mono hN,
    fun t ht k hk => ?_,fun t ht => ?_⟩
  · rw [mul_add]
    exact (norm_le_norm_sub_add _ (F t)).trans (add_le_add
      ((hs t ht).1.trans (mul_le_mul_of_nonneg_right g.lip_le (norm_nonneg _))) ((h.total t ht).trans ha))
  · have h₁ := (hs t ht).2.2 k hk
    rw [fast_sub,lp.coeFn_sub,Pi.sub_apply] at h₁
    linarith [abs_sub_abs_le_abs_sub ((G t).fst k) ((F t).fst k),hf' t ht k hk]
  · have h₁ := (coord_le _ j).trans (hs t ht).2.1
    rw [slow_sub,lp.coeFn_sub,Pi.sub_apply] at h₁
    linarith [abs_sub_abs_le_abs_sub ((G t).snd j) ((F t).snd j),hv' t ht]

end Charge

end FoldManifolds
