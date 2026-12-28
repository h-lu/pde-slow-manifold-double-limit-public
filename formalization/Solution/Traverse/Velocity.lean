module
public import Solution.Traverse.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time derivative of the fast mean correction at fixed label
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}

theorem TailBounds.time (ht : t ∈ Icc 0 (horizon p e)) (hw : w ∈ ballN n (2*p.r))
    (hh : TailBounds p n e E₀ m) :
    ∃ v, HasDerivAt (meanTail p n e m w) v t ∧
      (1 ≤ t → |v| ≤ E₀ * logLoss p (J p e)) := by
  have hx : par t w ∈ cylinder n (horizon p e) (2*p.r) := ⟨ht,hw⟩
  obtain ⟨hs,hr,_⟩ := hh _ hx _ le_rfl
  have hd := (hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w)
  refine ⟨_,aMeanCL.hasFDerivAt.comp_hasDerivAt t hd,fun h => (aMean_le _).trans ?_⟩
  rw [logLoss,← mul_assoc]; exact hr h

namespace EmbeddedCharts
variable (q : EmbeddedCharts p l K b C M a T c δ S)
include q

theorem mean_speed (he : e ∈ Ioc 0 S.ε₀)
    (hw : w ∈ ballN n (2*p.r)) (ht : t ∈ Ioo 0 (horizon p e)) (ht' : 1 ≤ t)
    (hd : HasDerivAt (aMean ∘ lead p n e (S.m e n) w) v t) :
    v-e^10 ≤ deriv (chartMean (S.m e n).ψ w) t := by
  obtain ⟨v',hd',hv⟩ := (q.tail he n).time (Ioo_subset_Icc_self ht) hw
  have hv' := (hv ht').trans (((q.start _ he).1.small q.exponent.le
    ⟨he.1,he.2.trans q.small.2.le⟩).1)
  have hh : HasDerivAt (chartMean (S.m e n).ψ w) (v+v') t := by
    refine (hd.add hd').congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (q.recovery he n).means hs hw
  rw [hh.deriv]; linarith [(abs_le.mp hv').1]

theorem mean_cont (he : e ∈ Ioc 0 S.ε₀) (hw : w ∈ ballN n (2*p.r)) :
    ContinuousOn (chartMean (S.m e n).ψ w) (Icc 0 (horizon p e)) := by
  have hY := (q.recovery he n).lead_extended hw.2
  have h₁ : ContinuousOn (aMean ∘ lead p n e (S.m e n) w) (Icc 0 (horizon p e)) :=
    aMeanCL.continuous.comp_continuousOn hY.full_cont
  have h₂ : ContinuousOn (meanTail p n e (S.m e n) w) (Icc 0 (horizon p e)) := by
    intro t ht
    obtain ⟨_,hd,_⟩ := (q.tail he n).time ht hw
    exact hd.continuousAt.continuousWithinAt
  exact (h₁.add h₂).congr (fun _ hs => (q.recovery he n).means hs hw)

end EmbeddedCharts

end FoldManifolds

