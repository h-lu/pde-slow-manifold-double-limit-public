module
public import Solution.Relaxation.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact difference and uniform multiplier estimate on the affine patch
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

def slopeExtra (p : Data) (l : ℕ) (b C : ℝ) := smoothCost p C (ageCost p l b C 1) (l+1)

theorem field_distance (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hx : K * ‖x - flat a‖ < r) (s : ℝ) : |field p x s - a| < r := by
  simpa only [field_sub p hh hL,field_flat p] using (ha.2.1 (x - flat a) s).trans_lt hx

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem base_box : K*‖flat p.b‖ ≤ b ∧ |p.b| ≤ b := by
  have hk := zero_le_one.trans h.alg.1
  have hv := h.entry
  rw [norm_flat,abs_of_pos hv]
  have hh := (mul_le_mul_of_nonneg_left (show p.b ≤ 2*p.b+2*p.d by linarith [h.scale]) hk).trans
    h.margin.le
  exact ⟨hh,(le_mul_of_one_le_left hv.le h.alg.1).trans hh⟩

theorem affine_product (ha : AffinePatch p r) (hw : pt x y ∈ fieldRegion K b 0)
    (hw' : pt x z ∈ fieldRegion K b 0)
    (hx : K * ‖x-flat (ub p)‖ < r) (hy : K * ‖y-flat p.b‖ < r) (hz : K * ‖z-flat p.b‖ < r) :
    rootLoad p (pt x y) - rootLoad p (pt x z) =
      mulX p (composeX p (partialScalar p.R.f eV) 0 (pt x (flat p.b))) (y-z) := by
  have hb : FieldBox K b 0 (pt x (flat p.b)) := ⟨hw.1.le,h.base_box.1,hw.2.2⟩
  have hc := h.budget.scalar.1
  have hd := h.order
  have hL := h.length
  have hg := h.alg
  have he : atField p p.R.f 0 (pt x y) - atField p p.R.f 0 (pt x z) =
      fun s => FoldManifolds.field p (y-z) s * atField p (partialScalar p.R.f eV) 0 (pt x (flat p.b)) s := by
    funext s
    simp only [Pi.sub_apply,atField,pt_fst,pt_snd,field_flat,field_sub p hd hL]
    exact ha.scalar hc (field_distance hd hL hg hx s) ((hg.2.1 _ _).trans hw.1.le)
      h.base_box.2 ((hg.2.1 _ _).trans hw.2.1.le) ((hg.2.1 _ _).trans hw'.2.1.le)
      (field_distance hd hL hg hy s) (field_distance hd hL hg hz s)
  rw [rootLoad,rootLoad,pt_fst,pt_fst,sub_sub_sub_cancel_right,mulX_comm]
  apply eq_of_coords
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,composeX,composeX,
    pack_apply (h.field_reg hw).1,pack_apply (h.field_reg hw').1,
    ← hb.insert hd hL hg (hc.partial norm_eV) h.jets,← he,
    scalarMode_sub p hL ((fieldRegion_box hw).continuous hg hd hL hc).continuousOn
      ((fieldRegion_box hw').continuous hg hd hL hc).continuousOn,mul_sub]
  rfl

theorem slope_extra (he : Elliptic p n x y) (hw : pt x y ∈ fieldRegion K b 0) :
    ExtraOrder p (slopeExtra p l b C)
      (composeX p (partialScalar p.R.f eV) 0 (pt x (flat p.b))) := by
  have hb : FieldBox K b 0 (pt x (flat p.b)) := ⟨hw.1.le,h.base_box.1,hw.2.2⟩
  refine hb.extra h.order h.length h.alg (h.extra.scalar.1.partial norm_eV)
    (by push_cast; linarith [h.jets]) (h.elliptic_age one_pos he hw) ?_
  intro j
  by_cases hj : j = 0
  · have hs : 0 ≤ compositionBound p b C l := Real.sqrt_nonneg _
    simp only [pt_snd,hj,flat_apply,ite_true,abs_of_pos h.entry,q,μ_zero,add_zero,one_mul]
    unfold ageCost
    linarith [h.base_box.2,le_abs_self p.b,h.budget.1]
  rw [pt_snd,flat_apply,ite_eq_right hj,abs_zero,mul_zero]
  exact (h.age_pos one_pos).le

end ForceJets


end FoldManifolds
