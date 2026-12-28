module
public import Solution.Extension.Singular
public import Solution.Attraction.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The entire prefix construction including uniqueness at every infinite-rank step
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
variable {Y₀ : ℝ} {u₀ v₀ y₀ : X} {h₀ : FrozenPlan p K}

theorem Construction.prefix_fluc (h : Construction p n e P₀ k m)
    (hx : x₀ ∈ cylinder n (horizon p e) (2*p.r)) (j : ℕ)
    (ht : t ∈ stepInterval p e) : fluc n (prefixPath p e m x₀ j t) := by
  change fluc n (partialPath (m.start (low p e x₀.snd)) (m.inc x₀) j t)
  induction j with
  | zero =>
    rw [partialPath_zero]
    exact (h.1 _ (low_mem hx.2 p e) (low_idem _ _ _)).1.fluc ht
  | succ j ih =>
    rw [partialPath_succ]
    have hy := (h.2 _ hx).1 j
    split at hy
    · exact ih.add (hy.1.fluc ht)
    · rw [hy,add_zero]
      exact ih

namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
include h hr

theorem construction (hs : SectionBox p A V L b) (he : e ∈ Ioc 0 E₀)
    (hm : Construction (viaReaction p R) n e P₀ k m) :
    Construction p n e P₀ k m := by
  refine ⟨fun w hw hl => ?_,fun x hx => ?_⟩
  · obtain ⟨hy,hi⟩ := hm.1 w hw hl
    refine ⟨(h.extended hr he (Subset.refl _)).mp hy,?_⟩
    rw [← h.base hr hs]
    exact hi
  · obtain ⟨hi,hψ,hz,H,hH,hu,hv⟩ := hm.2 x hx
    have ht := observation_mem hr.order hr.entry he.1 hx.1
    refine ⟨fun j => ?_,hψ,hz,H,(h.extended hr he (Icc_subset_Icc_left ht.1)).mp hH,hu,hv⟩
    have hj := hi j
    rw [show J (viaReaction p R) e = J p e from rfl] at hj
    split at hj
    · next hj' =>
      rw [ite_eq_left hj']
      have hf : ∀ t ∈ stepInterval p e, fluc n (prefixPath p e m x j t) :=
        fun t ht => hm.prefix_fluc hx j ht
      exact ⟨(h.mixed hr he hf).mp hj.1,fun _ hy => hj.2.1 _ ((h.mixed hr he hf).mpr hy),hj.2.2⟩
    · next hj' => rwa [ite_eq_right hj']

theorem one_step (he : e ∈ Ioc 0 E₀) (hs : OneStep (viaReaction p R) n e H C) :
    OneStep p n e H C := by
  intro τ ht j hj hk Z hz hf a
  obtain ⟨Y,hy,hu,hb⟩ := hs τ ht j hj hk Z hz hf a
  exact ⟨Y,(h.mixed hr he hf).mp hy,fun _ hy => hu _ ((h.mixed hr he hf).mpr hy),hb⟩

theorem envelope (he : S.ε₀ ≤ E₀) (hs : Envelope (viaReaction p R) S) : Envelope p S := by
  obtain ⟨hc,C,hC,hd⟩ := hs
  refine ⟨hc,C,hC,fun e hx => ⟨(hd e hx).1,fun n => ?_⟩⟩
  obtain ⟨h₀,h₁,h₂⟩ := (hd e hx).2 n
  exact ⟨h₀,h.one_step hr (Ioc_subset_Ioc_right he hx) h₁,h₂⟩

theorem propagates (he : e ∈ Ioc 0 E₀) (ht : 0 ≤ x₀.fst)
    (hp : Propagates (viaReaction p R) n e m x₀) : Propagates p n e m x₀ := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hp
  refine ⟨h₀,h₁,fun t ht => ?_,(h.extended hr he (fun _ hy =>
    observation_mem hr.order hr.entry he.1 ⟨ht.trans hy.1,hy.2⟩)).mp h₃⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h₂ _ ht
  refine ⟨h₀,h₁,h₂,fun j hj hk => ?_⟩
  obtain ⟨hu,hv,hh⟩ := h₃ j hj hk
  exact ⟨hu,hv,fun hz => hh ((h.slow_fix (by rw [hz]; exact contDiff_const)).trans hz)⟩

end RangeExtension

end FoldManifolds

