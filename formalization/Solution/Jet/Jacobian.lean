module
public import Solution.Jet.Bare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second-order remainder of the cutoff Jacobian on the interior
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


def secondLoad (p : Data) (n : ℕ) (e : ℝ) (x z y : E) :=
  loadPair n e (secondX p p.R.f e x z y,secondX p p.R.g e x z y)
def launchRemainder (H : ℝ) (x z y y' : E) :=
  H*‖x‖^2*‖y'‖+H*‖x-z‖*‖y'‖+H*‖z‖*‖y'-y‖

namespace CubicForces
variable (g : CubicForces p l K b C M D₀ H)
include g

theorem interior (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)
    (hf : ScalarBudget (l+4) b D₀ f₀) (hf' : ScalarBudget (l+2) b C f₀)
    (hx : ‖x.fst‖ < p.d) (hz : ‖x.snd‖ < p.d) (y : E) :
    jac p f₀ e t x (0,y) = fderiv ℝ (composeX p f₀ e) (cutPoint p e t x) y := by
  rw [g.jac_inside hf' he ht hx hz,g.derivative hf (g.mem he ht x),cutPoint,
    cut_inside p g.cutoff g.scale hx.le,cut_inside p g.cutoff g.scale hz.le]

theorem interior_rhs (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)
    (hx : ‖x.fst‖ < p.d) (hz : ‖x.snd‖ < p.d) (n : ℕ) (y : E) :
    rhsJac p n e t x (0,y) = loadPair n e
      (fderiv ℝ (composeX p p.R.f e) (cutPoint p e t x) y,
       fderiv ℝ (composeX p p.R.g e) (cutPoint p e t x) y) := by
  rw [g.rhs_apply he ht,g.interior he ht g.budget4.scalar.1 g.extra.scalar.1 hx hz,
    g.interior he ht g.budget4.scalar.2 g.extra.scalar.2 hx hz,loadPair_apply]

theorem load_error (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) (ht : t ∈ stepInterval p e)
    (hx : ‖x.fst‖ < p.d) (hz : ‖x.snd‖ < p.d)
    (hx₁ : ‖x₁.fst‖ < p.d) (hz₁ : ‖x₁.snd‖ < p.d) (n : ℕ) (z y y' : E) :
    ‖rhsJac p n e t x₁ (0,y') - rhsJac p n e t x (0,y') -
      secondLoad p n e (cutPoint p e t x) z y‖ ≤ 2*launchRemainder H (x₁-x) z y y' := by
  have hd : cutPoint p e t x₁-cutPoint p e t x = x₁-x := by
    rw [cutPoint,cutPoint,cut_inside p g.cutoff g.scale hx.le,cut_inside p g.cutoff g.scale hz.le,
      cut_inside p g.cutoff g.scale hx₁.le,cut_inside p g.cutoff g.scale hz₁.le,pt_sub,
      add_sub_add_left_eq_sub]
    rfl
  have hb (f : Scalar) (hf : ScalarBudget (l+4) b D₀ f) :=
    g.expansion hf (g.mem he ht x) (g.mem he ht x₁) y y' z
  rw [g.interior_rhs he ht hx hz,g.interior_rhs he ht hx₁ hz₁,secondLoad,
    ← map_sub,← map_sub,Prod.mk_sub_mk,Prod.mk_sub_mk,two_mul]
  refine (loadPair_bound n ⟨he.1.le,he'⟩ _ _).trans ?_
  simpa only [hd,launchRemainder] using add_le_add (hb _ g.budget4.scalar.1) (hb _ g.budget4.scalar.2)

end CubicForces

theorem Evolution.scale_full (hv : Evolution p pde e τ T V F) (r : ℝ) :
    Evolution p pde e τ T (r • V) (r • F) := by
  refine ⟨hv.1,continuousOn_const.smul hv.2.1,continuousOn_const.smul hv.2.2.1,
    fun _ _ => ⟨P_pde _,P_pde _⟩,?_⟩
  intro j
  simp only [Pi.smul_apply,WithLp.smul_fst,WithLp.smul_snd,lp.coeFn_smul,smul_eq_mul]
  exact ⟨(hv.2.2.2.2 j).1.scale r,(hv.2.2.2.2 j).2.scale r⟩

theorem MixedPulse.smul (h : MixedPulse p n e τ T A k w v Y) (hs : Sections p) (r : ℝ) :
    MixedPulse p n e τ T A k (r • w) v (r • Y) := by
  constructor
  · rw [Pi.smul_apply,h.seed,pairStart,pairStart,rootQuadratic,rootQuadratic,
      map_smul,map_smul,smul_apply]
    have he (x : X) : r • inverseRoot p n x = inverseRoot p n (r • x) := by
      refine eq_of_coords fun j => ?_
      simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hs.inverse_coordinate,P_apply]
      split <;> ring
    rw [← he]
    apply pt_ext <;> simp [WithLp.smul_fst,WithLp.smul_snd,pt_fst,pt_snd]
  refine (h.evolution.scale_full r).change_source fun t _ => ?_
  have hu : pureColumn p n e τ A k (r • w) t = r • pureColumn p n e τ A k w t := by
    rw [pureColumn,pureColumn,map_smul]
  simp only [Pi.smul_apply,smul_add,pairDrive,hu,map_smul,smul_apply]
  congr 1
  · rw [← map_smul,Prod.smul_mk,smul_zero]
  rw [← map_smul,Prod.smul_mk]

end FoldManifolds
