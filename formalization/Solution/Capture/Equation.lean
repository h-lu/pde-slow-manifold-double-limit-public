module
public import Solution.Capture.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The graph discrepancy as a forced diffusion with a positive spectral gap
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
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}

theorem par_continuousOn {ι : Type} [TopologicalSpace ι] {f : ι → ℝ} {g : ι → W} {S : Set ι}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) : ContinuousOn (fun t => par (f t) (g t)) S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.continuous.comp_continuousOn (hf.prodMk hg)

theorem ForceJets.fast_field_cont (h : ForceJets p l K b C M)
    (hc : ContinuousOn Y (Icc τ u)) (hy : ∀ t ∈ Icc τ u, Y t ∈ fieldRegion K b e) :
    ContinuousOn (composeX p p.R.f e ∘ Y) (Icc τ u) :=
  fun _ ht => (composeX_hasFDerivAt h.order h.length h.alg h.jets h.extra.scalar.1
    (hy _ ht)).continuousAt.comp_continuousWithinAt (hc _ ht)

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u) (m₀ : CaptureRoom q a r)
include h m₀

theorem gap_heat :
    Diffusion (fun j => if j = 0 then μ p 1 else μ p j) (3*a/e) u
      (q.block.gap n ∘ Y) (q.transverseInput n e Y) := by
  have h₀ := h.slow_age.trans h.in_range
  have hi := Icc_subset_Icc_left (b := u) h.positive_start.le
  have hs := h.curve q.domain h₀
  have hh := hs.value.mono (Icc_subset_Icc_left h.slow_age)
  have hf := footCL.continuous.comp_continuousOn hh
  have hg : ContinuousOn (q.block.G n ∘ footCL ∘ Y) (Icc (3*a/e) u) :=
    fun _ ht => ((q.block.graph_jets n).hasFDerivAt
      (h.label_mem m₀ (hi ht))).continuousAt.comp_continuousWithinAt (f := footCL ∘ Y) (hf _ ht)
  have hd : ContinuousOn (fderiv ℝ (q.block.G n) ∘ footCL ∘ Y) (Icc (3*a/e) u) :=
    fun _ ht => ((q.block.graph_jets n).derivative.hasFDerivAt
      (h.label_mem m₀ (hi ht))).continuousAt.comp_continuousWithinAt (f := footCL ∘ Y) (hf _ ht)
  refine ⟨h.in_range,(removeCL.continuous.comp_continuousOn h.velocity.value).sub hg,
    ?_,fun _ ht j => h.gap_derivative m₀ ht j⟩
  have hp : ContinuousOn (q.block.foot n ∘ Y) (Icc (3*a/e) u) :=
    pt_continuousOn ((flatLI.continuous.comp_continuousOn
      (timeCL.continuous.comp_continuousOn hf)).add hg)
      (labelCL.continuous.comp_continuousOn hf)
  have hq := q.domain.fast_field_cont hp (fun _ ht => h.graph_region m₀ (hi ht))
  have hw := q.domain.fast_field_cont hh (fun _ ht => h.region _ (hi ht))
  have hk : ContinuousOn (fun t => q.block.speed n (footCL (Y t))) (Icc (3*a/e) u) :=
    ((coeffCL 0).continuous.comp_continuousOn hq).congr (fun _ ht => h.speed_graph m₀ (hi ht))
  have hr := (h.slow_curve q.domain h₀ h.clock).speed.mono (Icc_subset_Icc_left h.slow_age)
  have hm := par_continuousOn (h.rise.speed.sub hk) hr
  exact (removeCL.continuous.comp_continuousOn
    ((projectionCL n).continuous.comp_continuousOn (hw.sub hq))).sub (hd.clm_apply hm)

end Flight

end FoldManifolds
