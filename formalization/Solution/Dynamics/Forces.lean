module
public import Solution.Dynamics.Values
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Lipschitz estimates for the source in order zero
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {y z F G : E} {e l u : ℝ} {Y Z : Path}
  {V : Set (ℝ × ℝ × ℝ)} {K K' : NNReal} {φ : Scalar}

def modes (p : Data) (φ : Scalar) (e : ℝ) (y : E) := pack (mode p φ e y)

theorem coeff_modes (h : Memℓp (mode p φ e y) 2) (j : ℕ) :
    coeff p (modes p φ e y) j = scalarMode p (atField p φ e y) j := by
  rw [coeff,modes,pack_apply h,mode_scalar]

theorem source.fast (h : source p n e y F) : F.fst = P n (modes p p.R.f e y) := by
  apply eq_of_coords
  intro j
  rw [(h.2 j).1,force,P_apply,modes,pack_apply h.1.1]

theorem source.slow_diff (h : source p n e y F) (h' : source p n e z G) :
    F.snd-G.snd = e • Q (P n (modes p p.R.g e y - modes p p.R.g e z)) := by
  apply eq_of_coords
  intro j
  simp only [lp.coeFn_sub, Pi.sub_apply,(h.2 j).2,(h'.2 j).2,slow,Q,P_one,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,P_apply,modes,
    pack_apply h.1.2.1,pack_apply h'.1.2.1]
  by_cases h₀ : j = 0 <;> by_cases hk : keeps n j <;> simp [h₀,hk,mul_sub]

theorem lower_P_bound (hh : 0 ≤ p.h) (n : ℕ) (x : X) :
    ‖lower p 0 (P n x)‖ ≤ ‖lower p 0 x‖ := by
  rw [lower_P p hh]
  exact norm_P_le _ _

theorem lower_Q_bound (hh : 0 ≤ p.h) (x : X) :
    ‖lower p 0 (Q x)‖ ≤ ‖lower p 0 x‖ := by
  rw [Q,lower_sub p hh,lower_P p hh]
  exact norm_Q_le _

theorem lower_smul {s : ℝ} (hs : s ≤ p.h) (c : ℝ) (x : X) :
    lower p s (c • x) = c • lower p s x := by
  apply eq_of_coords
  intro j
  simp [lower_coord p hs]
  ring

theorem field_diff_sq (hK : LipschitzOnWith K φ V) {s : ℝ}
    (hy : values p e y s ∈ V) (hz : values p e z s ∈ V) :
    (atField p φ e y s - atField p φ e z s)^2 ≤ (K:ℝ)^2 *
      ((field p y.fst s - field p z.fst s)^2 + (field p y.snd s - field p z.snd s)^2) := by
  have ht := hK.dist_le_mul _ hy _ hz
  simp only [values,Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg (field p y.snd s - field p z.snd s))] at ht
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rcases max_choice |field p y.fst s - field p z.fst s| |field p y.snd s - field p z.snd s|
    with h|h <;> rw [h,sq_abs] <;> nlinarith [sq_nonneg (field p y.fst s - field p z.fst s),
      sq_nonneg (field p y.snd s - field p z.snd s)]

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem modes_lipschitz (hK : LipschitzOnWith K φ V)
    (hy : ∀ s ∈ spatial p, values p e y s ∈ V) (hz : ∀ s ∈ spatial p, values p e z s ∈ V)
    (hy' : Memℓp (mode p φ e y) 2) (hz' : Memℓp (mode p φ e z) 2) :
    ‖lower p 0 (modes p φ e y - modes p φ e z)‖ ^2 ≤
      (K:ℝ)^2 * ‖obs p 0 (y-z)‖^2 := by
  have hv (x : E) (hx : ∀ s ∈ spatial p, values p e x s ∈ V) :
      ContinuousOn (atField p φ e x) (spatial p) :=
    hK.continuousOn.comp (values_at_continuous hh hL _ _).continuousOn (fun s hs => hx s hs)
  have cy := hv y hy
  have cz := hv z hz
  have hb := bessel_field p hh hL (cy.sub cz)
    (u := modes p φ e y - modes p φ e z) (fun j => by
      rw [coeff_sub,coeff_modes hy',coeff_modes hz',scalarMode_sub p hL cy cz])
  rw [← mul_le_mul_iff_left₀ hL]
  refine hb.trans ?_
  let a := field p (y-z).fst
  let b := field p (y-z).snd
  have ha : Continuous a := continuous_field p hh hL _
  have hb' : Continuous b := continuous_field p hh hL _
  have he : integralX p (fun s => (K:ℝ)^2 * (a s^2+b s^2)) =
      (K:ℝ)^2 * ‖obs p 0 (y-z)‖^2*p.L := by
    rw [integralX_const_mul,integralX,intervalIntegral.integral_add
      ((ha.fun_pow 2).intervalIntegrable _ _) ((hb'.fun_pow 2).intervalIntegrable _ _)]
    change (K:ℝ)^2 * (integralX p (fun s => a s ^ 2) + integralX p (fun s => b s ^ 2)) = _
    rw [integralX_sq p hh hL,integralX_sq p hh hL,WithLp.prod_norm_sq_eq_of_L2]
    change _ = (K:ℝ)^2 * (‖lower p 0 (y-z).fst‖^2 + ‖lower p 0 (y-z).snd‖^2)*p.L
    ring
  rw [← he]
  have hab := spatial_le p hL
  refine intervalIntegral.integral_mono_on hab
    (((cy.sub cz).fun_pow 2).intervalIntegrable_of_Icc hab)
    ((continuous_const.mul ((ha.fun_pow 2).add (hb'.fun_pow 2))).intervalIntegrable _ _) ?_
  intro s hs
  change (atField p φ e y s - atField p φ e z s)^2 ≤ (K:ℝ)^2 *
    (field p (y.fst-z.fst) s ^ 2 + field p (y.snd-z.snd) s ^ 2)
  rw [field_sub p hh hL,field_sub p hh hL]
  exact field_diff_sq hK (hy _ hs) (hz _ hs)

theorem source.lipschitz (h : source p n e y F) (h' : source p n e z G)
    (hf : LipschitzOnWith K p.R.f V) (hg : LipschitzOnWith K' p.R.g V)
    (hy : ∀ s ∈ spatial p, values p e y s ∈ V) (hz : ∀ s ∈ spatial p, values p e z s ∈ V) :
    ‖obs p 0 (F-G)‖^2 ≤ ((K:ℝ)^2 + e^2 * (K':ℝ)^2)*‖obs p 0 (y-z)‖^2 := by
  have h₀ : 0 ≤ p.h := by linarith
  rw [WithLp.prod_norm_sq_eq_of_L2,add_mul]
  change ‖lower p 0 (F.fst-G.fst)‖^2 + ‖lower p 0 (F.snd-G.snd)‖^2 ≤ _
  apply add_le_add
  · rw [h.fast,h'.fast,← P_sub]
    exact (pow_le_pow_left₀ (norm_nonneg _) (lower_P_bound h₀ _ _) 2).trans
      (modes_lipschitz hh hL hf hy hz h.1.1 h'.1.1)
  · rw [h.slow_diff h',lower_smul h₀,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      ((lower_Q_bound h₀ _).trans (lower_P_bound h₀ _ _)) 2).trans
      (modes_lipschitz hh hL hg hy hz h.1.2.1 h'.1.2.1)) (sq_nonneg _)


end FoldManifolds
