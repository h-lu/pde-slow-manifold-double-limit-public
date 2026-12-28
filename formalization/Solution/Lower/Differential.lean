module
public import Solution.Lower.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifying the low columns at an arbitrary transported label
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}


namespace StartChart
variable (h : StartChart p n e φ k f)
  (g : WaveLaunch p n l K b C M e (past p e) T δ A k)
  (hi : φ (past p e) = A (past p e))
include h g hi

theorem starter_value (ht : t ∈ stepInterval p e) (hw : ‖w‖ < 2*p.r) :
    starterMap p n e f (par t w) =
      bare p n e (past p e) (A (past p e)) k (activeLow p n e w) t := by
  obtain ⟨hm,hl⟩ := activeLow_mem n e hw
  change f.start (activeLow p n e w) t = _
  rw [h.seed.bare g.toForceJets g.small hm hl ht,hi]

theorem velocity (ht : t ∈ Ioo (past p e) (last p e)) (hw : ‖w‖ < 2*p.r) :
    baseColumn p n e f (par t w) (par 1 0) =
      freeVelocity p n e (past p e) (A (past p e)) k (activeLow p n e w) t := by
  have hd := ((h.smooth _ (Ioo_subset_Icc_self ht) _ hw).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w)
  rw [baseColumn_apply,par_fst,one_smul,freeVelocity,freeTime]
  congr 1
  refine (hd.congr_of_eventuallyEq ?_).deriv.symm
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (h.starter_value g hi (Ioo_subset_Icc_self hs) hw).symm

theorem direction (ht : t ∈ stepInterval p e) (hw : ‖w‖ < 2*p.r) (hv : activeLow p n e v = v) :
    baseColumn p n e f (par t w) (par 0 v) =
      freeColumn p n e (past p e) (A (past p e)) k (activeLow p n e w) v t := by
  have he : HasFDerivAt (fun z => par t z) parLabel w := by
    have he : (fun z => par t z) = fun z => par t 0 + parLabel z := by ext1; simp [par_add]
    rw [he]; exact parLabel.hasFDerivAt.const_add _
  have hd := ((h.smooth _ ht _ hw).differentiableAt one_ne_zero).hasFDerivAt.comp w he
  let B := fun z => bare p n e (past p e) (A (past p e)) k z t
  have hd' : B ∘ activeLow p n e =ᶠ[𝓝 w] starterMap p n e f ∘ (fun z => par t z) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z hz
    exact (h.starter_value g hi ht hz).symm
  have hh := (g.toLaunchTime.labels g.toForceJets g.data (A (past p e))
    (activeLow_mem n e hw).1.2 ht).hasFDerivAt.comp w (activeLow p n e).hasFDerivAt
  have heq := DFunLike.congr_fun ((hd.congr_of_eventuallyEq hd').unique hh) v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv] at heq
  rw [baseColumn_label]
  exact heq

end StartChart

theorem kept_mode_low (hj : 0 < j) (hk : keeps n j) (hj' : j < J p e) :
    activeLow p n e (modeLabel j) = modeLabel j := by
  rw [activeLow_apply,modeLabel_keep hj hk,low,modeLabel_keep hj (Or.inr hj')]

theorem wave_low (hj : 0 < j) (hj' : j < J p e) (a : ℝ) :
    low p e (a • modeLabel j) = a • modeLabel j := by
  change clipCL _ _ = _
  rw [map_smul,clipCL_apply,modeLabel_keep hj (Or.inr hj')]

end FoldManifolds

