module
public import Solution.Elliptic.Base
public import Solution.Curvature.Endpoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two independent endpoint variations of the elliptic entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

def modeLabel (j : ℕ) := axis (j-1)

theorem modeLabel_norm (j) : ‖modeLabel j‖ = 1 := norm_axis _

theorem modeLabel_ext (hj : 0 < j) : ext (modeLabel j) = axis j := by
  refine eq_of_coords fun k => ?_
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  cases k <;> simp [modeLabel,ext_succ]

theorem modeLabel_keep (hj : 0 < j) (hk : keeps n j) : clip n (modeLabel j) = modeLabel j := by
  apply extLI.injective
  rw [extLI_apply,extLI_apply,ext_clip,modeLabel_ext hj]
  refine eq_of_coords fun k => ?_
  rw [P_apply]
  by_cases h : k = j
  · rw [h,ite_eq_left hk]
  simp [axis_apply,h]

def waveWeight (p : Data) (j : ℕ) := (FoldManifolds.q p j)^(-p.h/2)

theorem waveWeight_pos (p : Data) (j : ℕ) : 0 < waveWeight p j :=
  Real.rpow_pos_of_pos (q_pos _ _) _

theorem field_axis (p : Data) (j : ℕ) (s : ℝ) :
    field p (axis j) s = waveWeight p j*basis p j s := by
  rw [field,tsum_eq_single j (fun i hi => by simp [coeff,hi])]
  simp [coeff,waveWeight]

def endpointCL (hh : 1/2 < p.h) (hL : 0 < p.L) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    (show X →ₗ[ℝ] ℝ from
      { toFun := fun x => field p x (-p.L/2)
        map_add' := fun x y => field_add p hh hL x y _
        map_smul' := fun c x => field_smul p hh hL c x _ })
    (2*‖weights p‖) (fun x => (Real.norm_eq_abs _).le.trans (abs_field_le p hh hL x _))

def endValues (hh : 1/2 < p.h) (hL : 0 < p.L) : E →L[ℝ] ℝ × ℝ :=
  (endpointCL hh hL ∘L fastCL).prod (endpointCL hh hL ∘L slowCL)

def rootSlope (p : Data) (j : ℕ) := qb p/(μ p j-pb p)

theorem Sections.slopes_ne (h : Sections p) (hL : 0 < p.L) : rootSlope p 1 ≠ rootSlope p 2 := by
  have h₁ := sub_pos.mpr (h.2.2.2.2.1.trans_le (μ_nonneg p 1))
  have h₂ := sub_pos.mpr (h.2.2.2.2.1.trans_le (μ_nonneg p 2))
  intro he
  have hi := mul_left_cancel₀ h.2.2.2.2.2.1.ne ((div_eq_div_iff h₁.ne' h₂.ne').mp he)
  rw [μ_eq_mul_sq p 2] at hi
  norm_num at hi
  linarith [μ_pos p hL Nat.one_pos]

namespace RootDomain
variable (h : RootDomain p δ) (hg : EntranceData p pde k₀)

def endMap (h : RootDomain p δ) (k : Critical) : W → ℝ × ℝ :=
  endValues h.order h.length ∘ pairLift p pde k ∘ clip 3

def endLinear (h : RootDomain p δ) (k : Critical) : W →L[ℝ] ℝ × ℝ :=
  endValues h.order h.length ∘L (fderiv ℝ (pairLift p pde k) 0 ∘L clipCL 3)

include hg in
theorem end_column (hj : 0 < j) (hj' : j < 3) :
    h.endLinear k₀ (modeLabel j) = (waveWeight p j*Real.sqrt 2) • (rootSlope p j,1) := by
  have hz : ‖(0:W)‖ < 2*p.r := by rw [norm_zero]; linarith [h.radius]
  have hf : fderiv ℝ (baseLift p pde k₀) 0 (modeLabel j) = rootSlope p j • axis j := by
    refine eq_of_coords fun i => ?_
    rw [h.base_multiplier hg,clip_pde,modeLabel_ext hj,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      axis_apply]
    by_cases hi : i = j
    · subst i; rfl
    rw [ite_eq_right hi,mul_zero,mul_zero]
  rw [endLinear,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,clipCL_apply,
    modeLabel_keep hj (Or.inr hj'),pairLift_derivative hg hz,hf,clip_pde,modeLabel_ext hj]
  change (field p (rootSlope p j • axis j) _,field p (axis j) _) = _
  rw [field_smul p h.order h.length,field_axis]
  simp [basis,hj.ne',show -p.L/2+p.L/2 = 0 by ring,mul_comm]

end RootDomain

end FoldManifolds
