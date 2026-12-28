module
public import Solution.Cut.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the projected forcing on a fixed finite-order window
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

def srcMap (p : Data) (F : Scalar) (e : ℝ) := composeX p F e ∘ cutMap p e
def jac (p : Data) (F : Scalar) (e t : ℝ) (x : E) := fderiv ℝ (srcMap p F e) (t,x)
def rhsMap (p : Data) (n : ℕ) (e : ℝ) (a : ℝ × E) := cutForce p n e a.1 a.2
def rhsJac (p : Data) (n : ℕ) (e t : ℝ) (x : E) := fderiv ℝ (rhsMap p n e) (t,x)

structure ForceJets (p : Data) (l : ℕ) (K b C M : ℝ) : Prop extends CutDomain p l K b C where
  extra : Budget (l+2) b C p.R
  radial : RadialBound p M

theorem CutDomain.force_jets (h : CutDomain p (l+1) K b C) (hl : p.h ≤ l)
    (hr : RadialBound p M) : ForceJets p l K b C M :=
  ⟨⟨h.order,h.length,h.alg,hl,
    ⟨h.budget.1,h.budget.2.1,h.budget.2.2.1,fun x hx k hk =>
      h.budget.2.2.2 x hx k (hk.trans (Nat.le_succ _))⟩,h.cutoff,h.scale,h.entry,h.margin⟩,
    h.budget,hr⟩

theorem CutDomain.more_jets (h : CutDomain p l K b C) : ∃ D M, ForceJets p l K b D M := by
  obtain ⟨D,hD⟩ := h.budget.2.2.1.budget h.budget.1 (l+2)
  obtain ⟨M,hM⟩ := radialCut_jets h.cutoff h.scale 2
  exact ⟨D,M,CutDomain.force_jets (b := b)
    ⟨h.order,h.length,h.alg,h.jets.trans (by exact_mod_cast Nat.le_succ _),
      hD,h.cutoff,h.scale,h.entry,h.margin⟩ h.jets hM⟩

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem resize (r : ℝ) : ForceJets {p with r := r} l K b C M :=
  ⟨h.toCutDomain.resize _,h.extra,h.radial⟩

theorem nn : 0 ≤ M := JetBounds.nn h.radial

theorem second_nn : 0 ≤ cutSecond p M := by
  have := h.nn
  have := h.scale
  unfold cutSecond; positivity

variable (hf : ScalarBudget (l+2) b C F)
  (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)
include he ht

include hf in
theorem src_smooth (x : E) : ContDiffAt ℝ 1 (srcMap p F e) (t,x) :=
  ((composeX_smooth h.order h.length h.alg h.jets (k := 1) hf
    (h.mem he ht x)).1.of_le (by simp)).comp (t,x) (f := cutMap p e)
      (cutMap_smooth h.cutoff h.scale e).contDiffAt

include hf in
theorem jac_apply (x : E) (z : ℝ × E) :
    jac p F e t x z = compositionD h.order h.length F e (cutPoint p e t x) (cutDiff p e x z) := by
  have hd := composeX_hasFDerivAt h.order h.length h.alg h.jets hf (h.mem he ht x)
  have hc := ((cutMap_smooth h.cutoff h.scale e).differentiable one_ne_zero (t,x)).hasFDerivAt
  rw [jac,srcMap,(hd.comp (t,x) (f := cutMap p e) hc).fderiv,
    ContinuousLinearMap.comp_apply,cutMap_fderiv h.cutoff h.scale]

theorem rhs_smooth (n : ℕ) (x : E) : ContDiffAt ℝ 1 (rhsMap p n e) (t,x) :=
  pt_contDiffAt ((projectionCL n).contDiff.contDiffAt.comp _ (h.src_smooth h.extra.scalar.1 he ht x))
    ((e • (removeCL.comp (projectionCL n))).contDiff.contDiffAt.comp _
      (h.src_smooth h.extra.scalar.2 he ht x))

theorem rhs_apply (n : ℕ) (x : E) (z : ℝ × E) :
    rhsJac p n e t x z = pt (P n (jac p p.R.f e t x z))
      (e • Q (P n (jac p p.R.g e t x z))) :=
  pt_fderiv ((projectionCL n).hasFDerivAt.comp _
    ((h.src_smooth h.extra.scalar.1 he ht x).differentiableAt one_ne_zero).hasFDerivAt)
    ((e • (removeCL.comp (projectionCL n))).hasFDerivAt.comp _
      ((h.src_smooth h.extra.scalar.2 he ht x).differentiableAt one_ne_zero).hasFDerivAt) z

include hf in
theorem jac_field (hi : i ∈ Icc (-p.h) p.h) (x z : E) :
    ‖lower p i (jac p F e t x (0,z))‖ ≤ cutLip p l b C * ‖obs p i z‖ := by
  have hd := (h.src_smooth hf he ht x).differentiableAt one_ne_zero
  apply variation_bound (lowerCL hi.2) hd.hasFDerivAt (0,z)
  filter_upwards [self_mem_nhdsWithin] with d hd'
  have hi' := composeX_lower h.order h.length h.alg hf.restrict h.jets hi
    (h.mem he ht (x + d • z)) (h.mem he ht x)
  have hu := cutPoint_lipschitz h.cutoff h.scale hi.2 e t (x+d • z) x
  rw [add_sub_cancel_left,obs_smul hi.2,norm_smul,Real.norm_eq_abs,
    abs_of_pos (show 0 < d from hd')] at hu
  rw [show (t,x) + d • ((0:ℝ),z) = (t,x + d • z) from
    Prod.ext (by simp) rfl]
  exact (hi'.trans (mul_le_mul_of_nonneg_left hu (compositionLip_nonneg _ _ _ _))).trans_eq
    (by unfold cutLip; ring)

end ForceJets

end FoldManifolds

