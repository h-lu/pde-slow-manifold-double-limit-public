module
public import Solution.Waves.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third order bounds in the open field region, before the radial cutoff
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
variable {P P' v₀ v₁ : BoxPoint} {f₀ : Scalar}

def secondX (p : Data) (f : Scalar) (e : ℝ) := fderiv ℝ (fderiv ℝ (composeX p f e))

structure CubicForces (p : Data) (l : ℕ) (K b C M D₀ H : ℝ) : Prop extends ForceJets p l K b C M where
  budget4 : Budget (l+4) b D₀ p.R
  big : 0 < H
  jet : ∀ (f : Scalar), ScalarBudget (l+4) b D₀ f →
    ∀ e, JetBounds (fieldRegion K b e) 3 H (composeX p f e)

theorem ForceJets.cubic (h : ForceJets p l K b C M) : ∃ D₀ H, CubicForces p l K b C M D₀ H := by
  obtain ⟨D₀,hd⟩ := h.budget.2.2.1.budget h.budget.1 (l+4)
  let m := fun i : ℕ => (2*productScale p)^i * compositionBound p b D₀ l
  obtain ⟨D,hD⟩ := ((finite_Iic 3).image m).bddAbove
  have hp : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D₀,_,h,hd,hp,fun f hf e => ⟨hp.le,fun x hx =>
    (composeX_smooth h.order h.length h.alg h.jets (k := 3) hf hx).1,fun x hx i hi => ?_⟩⟩
  exact (composeX_smooth h.order h.length h.alg h.jets (hf.mono (by omega : l+1+i ≤ _)) hx).2.trans
    ((hD (mem_image_of_mem m (mem_Iic.mpr hi))).trans (le_max_right _ _))

variable {x' y' : E}
namespace CubicForces
variable (h : CubicForces p l K b C M D₀ H) (hf : ScalarBudget (l+4) b D₀ f₀)
include h hf

theorem derivative (hx : x ∈ fieldRegion K b e) :
    fderiv ℝ (composeX p f₀ e) x = compositionD h.order h.length f₀ e x :=
  (composeX_hasFDerivAt h.order h.length h.alg h.jets (hf.mono (by omega)) hx).fderiv

theorem second_formula (hx : x ∈ fieldRegion K b e) (y z : E) :
    secondX p f₀ e x y z =
      mulX p (compositionD h.order h.length (partialScalar f₀ eU) e x y) z.fst +
      mulX p (compositionD h.order h.length (partialScalar f₀ eV) e x y) z.snd := by
  have ha := (multiplyPart h.order h.length fastCL).hasFDerivAt.comp x
    (composeX_hasFDerivAt h.order h.length h.alg h.jets (hf.partial norm_eU).restrict hx)
  have hb := (multiplyPart h.order h.length slowCL).hasFDerivAt.comp x
    (composeX_hasFDerivAt h.order h.length h.alg h.jets (hf.partial norm_eV).restrict hx)
  have hc := (ha.add hb).congr_of_eventuallyEq (f₁ := fderiv ℝ (composeX p f₀ e)) (by
    filter_upwards [(fieldRegion_open _ _ _).mem_nhds hx] with x hx
    exact h.derivative hf hx)
  rw [secondX,hc.fderiv]; rfl

theorem second_bound (hx : x ∈ fieldRegion K b e) (y z : E) :
    ‖secondX p f₀ e x y z‖ ≤ H*‖y‖*‖z‖ :=
  ((secondX p f₀ e x y).le_of_opNorm_le
    ((secondX p f₀ e x).le_of_opNorm_le ((h.jet _ hf e).derivative.derivative.norm_le hx) y) z)

theorem expansion (hx : x ∈ fieldRegion K b e) (hx' : x' ∈ fieldRegion K b e)
    (y y' z : E) :
    ‖fderiv ℝ (composeX p f₀ e) x' y' - fderiv ℝ (composeX p f₀ e) x y' -
      secondX p f₀ e x z y‖ ≤
      H*‖x'-x‖^2*‖y'‖ + H*‖x'-x-z‖*‖y'‖ + H*‖z‖*‖y'-y‖ := by
  have ht := (h.jet _ hf e).derivative.remainder
    (fieldRegion_convex (zero_le_one.trans h.alg.1) _ _) hx hx'
  have hh := ContinuousLinearMap.le_of_opNorm_le _ ht y'
  simp only [sub_apply] at hh
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hh (h.second_bound hf hx (x'-x-z) y')))
    (h.second_bound hf hx z (y'-y))))
  simp only [secondX,map_sub,sub_apply]
  abel_nf

end CubicForces

end FoldManifolds
