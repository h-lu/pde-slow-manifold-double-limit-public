module
public import Solution.Diffusion.Coupled
public import Solution.Entry.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform fast linearization on the field region
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}

theorem lower_zero (p : Data) (hs : s ≤ p.h) : lower p s 0 = 0 := (lowerCL hs).map_zero

def flatPair (a v : ℝ) := pt (flat a) (flat v)
def partialCost (p : Data) (l : ℕ) (b C : ℝ) := productScale p * compositionLip p b C l
theorem partialCost_nn (p : Data) (l : ℕ) (b C : ℝ) : 0 ≤ partialCost p l b C :=
  mul_nonneg (productScale_nonneg _) (compositionLip_nonneg _ _ _ _)

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem strong_lip (hf : ScalarBudget (l+1) b C F)
    (hx : x ∈ fieldRegion K b e) (hy : y ∈ fieldRegion K b e) :
    ‖composeX p F e x-composeX p F e y‖ ≤ compositionLip p b C l * ‖x-y‖ := by
  simpa only [lower_self,obs_self] using composeX_lower h.order h.length h.alg hf h.jets
    (s := p.h) ⟨by linarith [h.order],le_rfl⟩ hx hy

theorem partial_fast (hx : x ∈ fieldRegion K b e) (hy : flatPair a v ∈ fieldRegion K b e)
    (hs : s ∈ Icc (-p.h) p.h) (u : X) :
    ‖lower p s (compositionD h.order h.length p.R.f e x (pt u 0) - fu p.R (a,v,e) • u)‖ ≤
      partialCost p l b C * ‖x-flatPair a v‖ * ‖lower p s u‖ := by
  have hh := compositionD_variation h.order h.length hs x (pt (flat a) (flat v))
    (pt u 0) e p.R.f
  rw [compositionD_flat,pt_fst,pt_snd,smul_zero,add_zero,lower_zero p hs.2,norm_zero,
    mul_zero,add_zero] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [partialCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.strong_lip (h.extra.scalar.1.partial norm_eU) hx hy) (productScale_nonneg _)

theorem partial_pair (hx : x ∈ fieldRegion K b e) (hy : flatPair a v ∈ fieldRegion K b e)
    (hs : s ∈ Icc (-p.h) p.h) (z : E) :
    ‖lower p s (compositionD h.order h.length p.R.f e x z - fu p.R (a,v,e) • z.fst)‖ ≤
      partialCost p l b C * ‖x-flatPair a v‖ * ‖lower p s z.fst‖ +
        compositionLip p b C l * ‖lower p s z.snd‖ := by
  let T := compositionD h.order h.length p.R.f e x
  have he : T z = T (pt z.fst 0) + T (pt 0 z.snd) := by
    rw [← map_add,pt_add,add_zero,zero_add]; rfl
  have hg := compositionD_lower h.order h.length h.alg h.budget.scalar.1 h.jets hs hx (pt 0 z.snd)
  rw [obs,pt_fst,pt_snd,lower_zero p hs.2,pt_slow_norm] at hg
  change ‖lower p s (T z - _)‖ ≤ _
  rw [he,add_sub_right_comm,lower_add _ hs.2]
  exact (norm_add_le _ _).trans (add_le_add (h.partial_fast hx hy hs _) hg)

theorem linearize_pair (hw : flatPair a v ∈ fieldRegion K b e)
    (hx : x ∈ fieldRegion K b e) (hy : y ∈ fieldRegion K b e)
    (hr : ‖x-flatPair a v‖ ≤ r) (hr' : ‖y-flatPair a v‖ ≤ r)
    (hs : s ∈ Icc (-p.h) p.h) :
    ‖lower p s (composeX p p.R.f e x-composeX p p.R.f e y -
      fu p.R (a,v,e) • (x.fst-y.fst))‖ ≤
      partialCost p l b C * r * ‖lower p s (x.fst-y.fst)‖ +
        compositionLip p b C l * ‖lower p s (x.snd-y.snd)‖ := by
  let U := fieldRegion K b e ∩ closedBall (flatPair a v) r
  let T : E →L[ℝ] X := fu p.R (a,v,e) • fastCL
  have ha : LineDerivOn (fun z => composeX p p.R.f e z - T z)
      (fun z => compositionD h.order h.length p.R.f e z - T) U :=
    .of_hasFDerivAt fun z hz => (composeX_hasFDerivAt h.order h.length h.alg h.jets
      h.extra.scalar.1 hz.1).sub T.hasFDerivAt
  have hc : Convex ℝ U := (fieldRegion_convex (zero_le_one.trans h.alg.1) b e).inter
    (convex_closedBall _ _)
  have hx' : x ∈ U := ⟨hx,by rwa [mem_closedBall,dist_eq_norm]⟩
  have hy' : y ∈ U := ⟨hy,by rwa [mem_closedBall,dist_eq_norm]⟩
  change ‖lower p s (composeX p p.R.f e x - composeX p p.R.f e y - T (x-y))‖ ≤ _
  rw [map_sub,sub_sub_sub_comm]
  apply ha.lower_bound hc hs.2 hy' hx'
  intro z hz
  refine (h.partial_pair hz.1 hw hs (x-y)).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (partialCost_nn _ _ _ _))
      (norm_nonneg _)) le_rfl)
  simpa only [mem_closedBall,dist_eq_norm] using hz.2

end ForceJets


end FoldManifolds
