module
public import Solution.PulseMove.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifying the time and label columns of a launch with the actual chart derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}

structure AtRoot (p : Data) (l n : ℕ) (K b C M δ N e H : ℝ) (A : ℝ → ℝ)
    (κ : Critical) (g : Frame) : Prop where
  data : ColumnData p l K b C M δ N e A
  gate : StartingCut p e (forceLip p l b C) H
  seed : Starter p n e A κ g
  smooth : StartSmooth p n e g
  entrance : EntranceData p n κ

namespace AtRoot
variable (h : AtRoot p l n K b C M δ N e H A κ g)
include h

theorem starter_value (ht : t ∈ stepInterval p e) (hw : ‖w₀‖ < 2*p.r) :
    starterMap p n e g (par t w₀) =
      bare p n e (past p e) (A (past p e)) κ (activeLow p n e w₀) t := by
  obtain ⟨hm,hl⟩ := activeLow_mem n e hw
  change g.start (activeLow p n e w₀) t = _
  rw [h.seed.bare h.data.force h.data.launch.small hm hl ht]

theorem velocity (ht : t ∈ Ioo (past p e) (last p e)) (hw : ‖w₀‖ < 2*p.r) :
    baseColumn p n e g (par t w₀) (par 1 0) =
      freeVelocity p n e (past p e) (A (past p e)) κ (activeLow p n e w₀) t := by
  have hd := ((h.smooth _ (Ioo_subset_Icc_self ht) _ hw).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w₀)
  rw [baseColumn_apply,par_fst,one_smul,freeVelocity,freeTime]
  congr 1
  refine (hd.congr_of_eventuallyEq ?_).deriv.symm
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (h.starter_value (Ioo_subset_Icc_self hs) hw).symm

theorem direction (ht : t ∈ stepInterval p e) (hw : ‖w₀‖ < 2*p.r) (hv : activeLow p n e v₀ = v₀) :
    baseColumn p n e g (par t w₀) (par 0 v₀) =
      freeColumn p n e (past p e) (A (past p e)) κ (activeLow p n e w₀) v₀ t := by
  have he : HasFDerivAt (fun z => par t z) parLabel w₀ := by
    have he : (fun z => par t z) = fun z => par t 0 + parLabel z := by ext1; simp [par_add]
    rw [he]; exact parLabel.hasFDerivAt.const_add _
  have hd := ((h.smooth _ ht _ hw).differentiableAt one_ne_zero).hasFDerivAt.comp w₀ he
  let B := fun z => bare p n e (past p e) (A (past p e)) κ z t
  have hd' : B ∘ activeLow p n e =ᶠ[𝓝 w₀] starterMap p n e g ∘ (fun z => par t z) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z hz
    exact (h.starter_value ht hz).symm
  have hh := (h.data.launch.labels h.data.force h.entrance (A (past p e))
    (activeLow_mem n e hw).1.2 ht).hasFDerivAt.comp w₀ (activeLow p n e).hasFDerivAt
  have heq := DFunLike.congr_fun ((hd.congr_of_eventuallyEq hd').unique hh) v₀
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv] at heq
  rw [baseColumn_label]
  exact heq


theorem label (ht : t ∈ stepInterval p e) (hw : ‖w₀‖ < 2*p.r)
    (hv : activeLow p n e v₀ = v₀) :
    fderiv ℝ (starterMap p n e g) (par t w₀) (par 0 v₀) =
      rootCol p n e A κ t (activeLow p n e w₀) v₀ := by
  rw [← baseColumn_label]
  exact h.direction ht hw hv

end AtRoot

end FoldManifolds

