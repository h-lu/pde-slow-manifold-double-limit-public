module
public import Solution.Extension.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Original reduced and outgoing solutions with a single fluctuation radius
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
namespace CommonRange
variable (h : CommonRange p R K A V E₀ d Y₀)
include h

theorem reduced (hg : SectionGraph (viaReaction p R) Y₀ n d k)
    (hy : Reduced (viaReaction p R) n d k w₀) : Reduced p n d k w₀ := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,H,hc,hv,ht⟩ := hy
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,H,hc,fun t ht => ?_,ht⟩
  obtain ⟨hb,hp,h₀,hs⟩ := hv t ht
  have ha := (hg.2.2.2.2.2.2.2.2.2.1 _ hp hb).1
  exact ⟨hb,hp,h₀,fun j => (hs j).trans ((h.surface_values hg hb hp ha).slow_eq n j)⟩

theorem outgoing (hg : SectionGraph (viaReaction p R) Y₀ n d k)
    (hy : Reduced (viaReaction p R) n d k w₀) (ho : Outgoing (viaReaction p R) n d k w₀) :
    Outgoing p n d k w₀ := by
  have hp := h.actual.entry
  have hr : 0 < p.ρ := by obtain ⟨_,_,hs⟩ := h.box; exact hs.sections.2.1
  have ha : p.ρ < d.A := hg.2.2.1
  have hv := hy.in_branch (right_mem_Icc.mpr ((half_pos hp).trans hy.1).le)
  have hj : |foldA k w₀| < p.ρ/4 := hy.2.2.2.2.2.2.1
  have hu (a : ℝ) (ha' : a ∈ Icc (foldA k w₀) p.ρ) :
      SameValues p R 0 (pt (surface k a (contact k w₀)) (contact k w₀)) := by
    exact h.surface_values hg hv.1 hv.2 (abs_lt.mpr
      ⟨by linarith [(abs_lt.mp hj).1,ha'.1],ha'.2.trans_lt ha⟩)
  obtain ⟨hf,y,hy,h₀,hg⟩ := ho
  refine ⟨fun a ha => ?_,y,hy,h₀,fun s hs => ?_⟩
  · rw [← (hu a ha).velocity]
    exact hf _ ha
  · obtain ⟨hi,hd,F,hF,hc⟩ := hg s hs
    refine ⟨hi,?_,F,hF,fun t ht => ?_⟩
    · rw [← (hu _ (Ioc_subset_Icc_self hi)).velocity]
      exact hd
    · exact ((hu _ (Ioc_subset_Icc_self (hg _ ht.2).1)).source_eq _ _).mp (hc _ ht)

theorem singular (hs : SectionSingular (viaReaction p R) Y₀ n d k) :
    SectionSingular p Y₀ n d k := by
  refine ⟨h.graph hs.1,fun w hw => ?_⟩
  obtain ⟨hy,ho,hc⟩ := hs.2 w hw
  exact ⟨h.reduced hs.1 hy,h.outgoing hs.1 hy ho,hc⟩

theorem core (hy : 0 < Y₀) (he : S.ε₀ ∈ Ioo 0 (1/16))
    (hg : ∀ n, SectionSingular (viaReaction p R) Y₀ n d (S.crit n)) :
    SectionCore p K S := by
  obtain ⟨_,_,hs⟩ := h.box
  obtain ⟨_,_,_,hr,hp,hq,_⟩ := hs.sections
  exact ⟨scale_of_order_length _ h.actual.order h.actual.length,he,hr,hp,hq,d,Y₀,hy,
    h.margins,fun n => h.singular (hg n)⟩

end CommonRange

end FoldManifolds

