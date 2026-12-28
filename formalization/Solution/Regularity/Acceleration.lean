module
public import Solution.Regularity.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the fast evolution on an interior slow-time strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}

def projectedD (h : ForceJets p l K b C M) (n : ℕ) (F : Scalar) (e : ℝ) (w : E) :=
  projectionCL n ∘L compositionD h.order h.length F e w

namespace ForceJets
variable (h : ForceJets p l K b C M)

theorem d_cont (hf : ScalarBudget (l+2) b C F) (hw : w ∈ fieldRegion K b e) :
    ContinuousAt (compositionD h.order h.length F e) w := by
  have hc (d : BoxPoint) (hd : ‖d‖ = 1) :
      ContinuousAt (composeX p (partialScalar F d) e) w :=
    (composeX_lipschitz h.order h.length h.alg (hf.partial hd) h.jets e).continuousOn.continuousAt
      ((fieldRegion_open _ _ _).mem_nhds hw)
  exact ((multiplyPart h.order h.length fastCL).continuous.continuousAt.comp (hc eU norm_eU)).add
    ((multiplyPart h.order h.length slowCL).continuous.continuousAt.comp (hc eV norm_eV))

theorem projected_curve (hf : ScalarBudget (l+2) b C F) (n : ℕ) (hy : TimeCurve τ u Y Z)
    (hw : ∀ t ∈ Icc τ u, Y t ∈ fieldRegion K b e) :
    TimeCurve τ u (fun t => P n (composeX p F e (Y t))) (fun t => projectedD h n F e (Y t) (Z t)) := by
  have hc : TimeCurve τ u (composeX p F e ∘ Y)
      (fun t => compositionD h.order h.length F e (Y t) (Z t)) := by
    have hd (t) (ht : t ∈ Icc τ u) :=
      composeX_hasFDerivAt h.order h.length h.alg h.jets hf (hw t ht)
    refine ⟨fun t ht => (hd _ ht).continuousAt.comp_continuousWithinAt (hy.value t ht),
      ?_,fun t ht => (hd _ (Ioo_subset_Icc_self ht)).comp_hasDerivAt t (hy.derive t ht)⟩
    exact (show ContinuousOn (compositionD h.order h.length F e ∘ Y) (Icc τ u) from fun t ht =>
      (h.d_cont hf (hw _ ht)).comp_continuousWithinAt (hy.value t ht)).clm_apply hy.speed
  exact hc.map (projectionCL n)

end ForceJets

def speedLoad (h : ForceJets p l K b C M) (n : ℕ) (e : ℝ) (Y Z : Path) (t : ℝ) :=
  projectedD h n p.R.f e (Y t) (Z t)

theorem Diffusion.derivative_flow {ν : ℕ → ℝ} {f' g' : ℝ → X}
    (h : Diffusion ν τ u f g) (hf : TimeCurve τ u f f') (hg : TimeCurve τ u g g') :
    Diffusion ν τ u f' g' := by
  refine ⟨h.order,hf.speed,hg.speed,fun t ht j => ?_⟩
  have hh (s) (hs : s ∈ Ioo τ u) : f' s j = -ν j * f s j + g s j :=
    ((hf.map (coeffCL j)).derive s hs).unique (h.ode s hs j)
  refine ((((hf.map (coeffCL j)).derive t ht).const_mul (-ν j)).add
    ((hg.map (coeffCL j)).derive t ht)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hh s hs

structure FastMotion (h : ForceJets p l K b C M) (n : ℕ) (e τ u : ℝ) (Y Z : Path) : Prop where
  base : TimeCurve τ u Y Z
  speed : Diffusion (μ p) τ u (fastPath Z) (speedLoad h n e Y Z)

theorem MovingFields.motion (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (hu : 2*a/e ≤ u) :
    FastMotion h n e (2*a/e) u Y (fullSpeed p n e Y) := by
  have hi : 0 ≤ 2*a/e := (m.inclusion (left_mem_Icc.mpr hu)).1
  have hc := m.curve h hu
  refine ⟨hc,(m.heat_fast.restrict hi hu le_rfl).derivative_flow
    (hc.map fastCL) (h.projected_curve h.extra.scalar.1 n hc ?_)⟩
  exact fun _ ht => m.region _ (m.inclusion ht)

end FoldManifolds

