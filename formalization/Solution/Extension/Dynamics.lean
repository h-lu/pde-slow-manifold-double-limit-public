module
public import Solution.Extension.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the arbitrary-path mixed equation and the two finite row tests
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
namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
include h hr

theorem same (he : e ∈ Ioc 0 E₀) (ht : t ∈ stepInterval p e) (hw : bMean w = 0) :
    SameValues p R e (cutPoint p e t w) :=
  ⟨hr.length,fun _ hs => (h.cut _ (hr.full he ht hw hs)).1,
    fun _ hs => (h.cut _ (hr.full he ht hw hs)).2,fun _ hs =>
      ⟨⟨h.fast.contDiffAt,h.slow.contDiffAt⟩,hr.smooth _ (hr.full he ht hw hs)⟩⟩

theorem rhs (he : e ∈ Ioc 0 E₀) (ht : t ∈ stepInterval p e) (hw : fluc n w) :
    extendedRhs (viaReaction p R) n e t w z ↔ extendedRhs p n e t w z := by
  have h₀ := h.same hr he ht hw.2
  unfold extendedRhs
  simp only [show cutPoint (viaReaction p R) e t w = cutPoint p e t w from rfl,
    h₀.regular,h₀.fast_eq,h₀.slow_eq]

theorem extended (he : e ∈ Ioc 0 E₀) (hi : Icc u v ⊆ stepInterval p e) :
    Extended (viaReaction p R) n e u v Y ↔ Extended p n e u v Y := by
  constructor
  · rintro ⟨F,hF,hf⟩
    exact ⟨F,hF,fun t ht => ⟨(hf _ ht).1,(h.rhs hr he (hi ht) (hf _ ht).1).mp (hf _ ht).2⟩⟩
  · rintro ⟨F,hF,hf⟩
    exact ⟨F,hF,fun t ht => ⟨(hf _ ht).1,(h.rhs hr he (hi ht) (hf _ ht).1).mpr (hf _ ht).2⟩⟩

theorem mixed (he : e ∈ Ioc 0 E₀) (hz : ∀ t ∈ stepInterval p e, fluc n (Z t)) :
    Mixed (viaReaction p R) n e τ j a Z Y ↔ Mixed p n e τ j a Z Y := by
  constructor
  · rintro ⟨hy,hb,F,G,hF,hG,hi,hj⟩
    refine ⟨hy,hb,F,G,hF,hG,hi,fun t ht => ?_⟩
    obtain ⟨hc,h₁,h₂⟩ := hj t ht
    exact ⟨hc,(h.rhs hr he ht (hz t ht)).mp h₁,(h.rhs hr he ht ((hz t ht).add hc)).mp h₂⟩
  · rintro ⟨hy,hb,F,G,hF,hG,hi,hj⟩
    refine ⟨hy,hb,F,G,hF,hG,hi,fun t ht => ?_⟩
    obtain ⟨hc,h₁,h₂⟩ := hj t ht
    exact ⟨hc,(h.rhs hr he ht (hz t ht)).mpr h₁,(h.rhs hr he ht ((hz t ht).add hc)).mpr h₂⟩

theorem step_cost (he : e ∈ Ioc 0 E₀) (hs : StepCost p n e H C) :
    StepCost (viaReaction p R) n e H C :=
  fun τ ht j hj Z hz hf a Y hy => hs τ ht j hj Z hz hf a Y ((h.mixed hr he hf).mp hy)

theorem row_cost (he : e ∈ Ioc 0 E₀) (hs : RowCost p n e H C) :
    RowCost (viaReaction p R) n e H C := by
  intro j hj k hk d hd Z hz hf l hl u hu hdir
  obtain ⟨D₀,hd₀,h₁,h₂⟩ := hs j hj k hk hd Z hz hf l hl u hu hdir
  refine ⟨D₀,fun t ht => ?_,h₁,h₂⟩
  apply (hd₀ t ht).congr_of_eventuallyEq
  exact Eventually.of_forall fun a => (h.same hr he ht
    (w := Z t + pt (a • axis k) 0) (by
      simp only [bMean,WithLp.add_snd,pt_snd,add_zero]; exact (hf _ ht).2)).fast_eq n k

end RangeExtension

end FoldManifolds

