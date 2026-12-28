module
public import Solution.Orders.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strictly increasing changes of time on closed intervals
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}

structure TimeChange (a b c d : ℝ) (φ : ℝ → ℝ) : Prop where
  order : a ≤ b
  cont : ContinuousOn φ (Icc a b)
  mono : StrictMonoOn φ (Icc a b)
  left : φ a = c
  right : φ b = d

namespace TimeChange
variable (h : TimeChange a b c d φ)
include h

theorem image : φ '' Icc a b = Icc c d := by
  rw [h.cont.image_Icc_of_monotoneOn h.order h.mono.monotoneOn,h.left,h.right]

theorem maps : MapsTo φ (Icc a b) (Icc c d) := mapsTo_iff_image_subset.mpr h.image.subset

theorem onto (ht : t ∈ Icc c d) : ∃ x ∈ Icc a b, φ x = t := h.image.symm.subset ht

theorem order' : c ≤ d := (nonempty_Icc.mp (h.maps.nonempty (nonempty_Icc.mpr h.order)))

theorem inner : MapsTo φ (Ioo a b) (Ioo c d) := by
  rw [← h.left,← h.right]
  exact h.mono.mapsTo_Ioo

theorem restrict (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    TimeChange s t (φ s) (φ t) φ :=
  ⟨ht.1,h.cont.mono (Icc_subset_Icc hs.1 ht.2),h.mono.mono (Icc_subset_Icc hs.1 ht.2),rfl,rfl⟩

theorem comp (hg : TimeChange c d a' b' ψ) : TimeChange a b a' b' (ψ ∘ φ) :=
  ⟨h.order,hg.cont.comp h.cont h.maps,hg.mono.comp h.mono h.maps,
    by rw [Function.comp_apply,h.left,hg.left],by rw [Function.comp_apply,h.right,hg.right]⟩

def iso : Icc a b ≃o Icc c d :=
  StrictMono.orderIsoOfSurjective (h.maps.restrict φ _ _)
    (fun x y hxy => h.mono x.2 y.2 hxy) fun y => by
      obtain ⟨x,hx,he⟩ := h.onto y.2
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem iso_val (x : Icc a b) : (h.iso x).val = φ x := rfl

theorem inverse : ∃ ψ, TimeChange c d a b ψ ∧ ∀ t ∈ Icc c d, φ (ψ t) = t := by
  let g := fun t : ℝ => if ht : t ∈ Icc c d then (h.iso.symm ⟨t,ht⟩).val else 0
  have he (t : Icc c d) : g t = (h.iso.symm t).val := dite_eq_left t.2
  have hh (t) (ht : t ∈ Icc c d) : φ (g t) = t := by
    rw [he ⟨t,ht⟩,← h.iso_val,h.iso.apply_symm_apply]
  have hi (t) (ht : t ∈ Icc a b) : g (φ t) = t := by
    rw [← h.iso_val ⟨t,ht⟩,he,h.iso.symm_apply_apply]
  refine ⟨g,⟨h.order',?_,?_,?_,?_⟩,hh⟩
  · exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp h.iso.symm.continuous).congr (fun t => (he t).symm))
  · intro x hx y hy hxy
    rw [he ⟨x,hx⟩,he ⟨y,hy⟩]
    exact h.iso.symm.strictMono (show (⟨x,hx⟩ : Icc c d) < ⟨y,hy⟩ from hxy)
  · rw [← h.left]; exact hi _ (left_mem_Icc.mpr h.order)
  · rw [← h.right]; exact hi _ (right_mem_Icc.mpr h.order)

end TimeChange

end FoldManifolds
