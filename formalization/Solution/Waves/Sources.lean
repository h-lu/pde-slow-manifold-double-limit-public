module
public import Solution.Waves.Cubic
public import Solution.Waves.Product
public import Solution.Waves.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two scalar Hessians in stored Fourier coordinates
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

theorem CubicForces.axes (h : CubicForces p l K b C M D₀ H)
    (hf : ScalarBudget (l+4) b D₀ f₀)
    (hx : pt (flat α) (flat β) ∈ fieldRegion K b e) (hp : (α,β,e) ∈ closedBall (0:BoxPoint) b)
    (j i m : ℕ) (a b' c d : ℝ) :
    secondX p f₀ e (pt (flat α) (flat β)) (singlePair j a b') (singlePair i c d) m =
      pairWeight p j i m * hessianValue f₀ (α,β,e) a b' c d := by
  have he := (hf.2 _ hp).1
  rw [h.second_formula hf hx,compositionD_flat,compositionD_flat,
    second_partial he,second_partial he,second_partial he,second_partial he,
    hessian_expand he]
  simp only [singlePair,pt_fst,pt_snd,mulX_add_left h.order h.length,
    mulX_smul_left h.order h.length,mulX_smul_right h.order h.length,lp.coeFn_add,
    Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axes_product h.order h.length]
  have hsym := he.isSymmSndFDerivAt (by simp)
  rw [show second f₀ (α,β,e) eV eU = second f₀ (α,β,e) eU eV from hsym _ _]
  ring

theorem CubicForces.entry_axes (h : CubicForces p l K b C M D₀ H)
    (hs : Sections p) (j i m : ℕ) (a b' c d : ℝ) :
    secondX p p.R.f 0 (rootState p) (singlePair j a b') (singlePair i c d) m =
      pairWeight p j i m * hessianValue p.R.f (entryPoint p) a b' c d := by
  have he : |(0:ℝ)| ≤ p.b := by simpa using h.entry.le
  have ha := (le_max_left _ _).trans hs.2.2.1.le
  have hv : |p.b| ≤ 2*p.b := by rw [abs_of_pos h.entry]; linarith [h.entry]
  exact h.axes h.budget4.scalar.1 (h.flat_region he ha hv) (h.scalar_box he ha hv) _ _ _ _ _ _ _

theorem CubicForces.flat_axes (h : CubicForces p l K b C M D₀ H)
    (g : WaveWindow p l K b C M e τ T A)
    (hf : ScalarBudget (l+4) b D₀ f₀) (ht : t ∈ Icc τ T)
    (j i m : ℕ) (a b' c d : ℝ) :
    secondX p f₀ e (pt (flat (A t)) (flat (clock p e t))) (singlePair j a b')
      (singlePair i c d) m =
      pairWeight p j i m * hessianValue f₀ (rowPoint p A e t) a b' c d :=
  h.axes hf (h.flat_region (by rw [abs_of_pos g.small.1]; exact g.small.2)
    (g.band t ht).le (clock_le p h.order g.small (g.range (g.span ht))))
      (g.in_box ht) _ _ _ _ _ _ _

end FoldManifolds
