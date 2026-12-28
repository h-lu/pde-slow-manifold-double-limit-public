module
public import Solution.Elliptic.Linearize
public import Solution.Window.RowSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the radial factor on every prefix
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s t e : ℝ} {n j l : ℕ} {x y z : X}

theorem JetBounds.of_compact {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set V} {u : V → Y} {k : ℕ}
    (hc : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ k u x) :
    ∃ M, JetBounds S k M u := by
  have hi (i : ℕ) (hi : i ≤ k) : ∃ M, ∀ x ∈ S, ‖iteratedFDeriv ℝ i u x‖ ≤ M := by
    have ht : ContinuousOn (fun x => ‖iteratedFDeriv ℝ i u x‖) S := fun x hx =>
      ((h x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm.continuousWithinAt
    obtain ⟨M,hM⟩ := hc.bddAbove_image ht
    exact ⟨M,fun x hx => hM (mem_image_of_mem _ hx)⟩
  choose! M hM using hi
  obtain ⟨N,hN⟩ := ((finite_Iic k).image M).bddAbove
  exact ⟨max 0 N,le_max_left _ _,h,fun x hx i h' =>
    (hM i h' x hx).trans ((hN (mem_image_of_mem M h')).trans (le_max_right _ _))⟩

theorem norm_sq_jets (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    ∃ M, JetBounds (closedBall (0:X) r) k M (fun x => ‖x‖^2) := by
  let L : X →L[ℝ] X →L[ℝ] ℝ := 2 • (innerSL ℝ (E := X))
  have hL : fderiv ℝ (fun x : X => ‖x‖^2) = L := fderiv_norm_sq
  have hi : JetBounds (closedBall (0:X) r) k (‖L‖*r+‖L‖) L :=
    .clm L (by positivity) (fun x hx => (L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)))
  refine ⟨max (r^2) (‖L‖*r+‖L‖),(sq_nonneg _).trans (le_max_left _ _),
    fun _ _ => (contDiff_id.norm_sq ℝ).contDiffAt,fun x hx i hi' => ?_⟩
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) _).trans
      (le_max_left _ _)
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,hL]
    exact (hi.bound _ hx _ (Nat.le_of_succ_le hi')).trans (le_max_right _ _)

def radialCut (p : Data) (x : X) := p.χ (‖x‖^2 / p.d^2)
def radialSlope (p : Data) (x : X) := fderiv ℝ (radialCut p) x

theorem radialCut_smooth (hχ : Cutoff p.χ) :
    ContDiff ℝ ∞ (radialCut p) := hχ.1.comp ((contDiff_id.norm_sq ℝ).div_const _)

theorem radialCut_off (hχ : Cutoff p.χ) (hd : 0 < p.d) (hx : 2*p.d < ‖x‖) :
    radialCut p =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact (hχ.2 _).2.2 ((le_div_iff₀ (by positivity : 0 < p.d^2)).mpr
    (by nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*p.d) hy.le 2]))

theorem radialCut_jets (hχ : Cutoff p.χ) (hd : 0 < p.d) (k : ℕ) :
    ∃ M, JetBounds univ k M (radialCut p) := by
  let u : ℝ → ℝ := fun s => p.χ (s/p.d^2)
  have hc : ContDiff ℝ ∞ u := hχ.1.comp (contDiff_id.div_const _)
  obtain ⟨_,hu⟩ := JetBounds.of_compact (k := k) (isCompact_Icc (a := (0:ℝ)) (b := (2*p.d)^2))
    (fun _ _ => hc.contDiffAt.of_le (by simp))
  obtain ⟨_,hs⟩ := norm_sq_jets (2*p.d) (by positivity) k
  have ha := hu.comp hs (fun x hx => ⟨sq_nonneg _,
    pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2⟩)
  refine ⟨_,ha.nn,fun x _ => (radialCut_smooth hχ).contDiffAt.of_le (by simp),
    fun x _ i hi => ?_⟩
  rcases le_or_gt ‖x‖ (2*p.d) with hx|hx
  · exact ha.bound x (mem_closedBall_zero_iff.mpr hx) i hi
  rw [((radialCut_off hχ hd hx).iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds,
    iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
  exact ha.nn

def RadialBound (p : Data) (M : ℝ) := JetBounds univ 2 M (radialCut p)

end FoldManifolds
