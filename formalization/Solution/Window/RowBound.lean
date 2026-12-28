module
public import Solution.Window.RowSmooth
public import Solution.Dynamics.Forces
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of the input and output weights on one fast row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {K : NNReal} {C b e : ℝ} {y z : E} {g : ℝ → ℝ}

theorem single_bessel (hL : 0 < p.L) (hg : ContinuousOn g (spatial p)) (k : ℕ) :
    scalarMode p g k ^ 2 * p.L ≤ integralX p (fun s => g s ^ 2) := by
  let a := scalarMode p g k
  have ha : integralX p (fun s => g s * basis p k s) = a*p.L :=
    (div_eq_iff hL.ne').mp rfl
  have hb : integralX p (fun s => basis p k s * basis p k s) = p.L := by
    simpa [integralX] using integral_basis_mul p hL k k
  have hc := (continuous_basis p k).continuousOn (s := spatial p)
  have hi := (hg.fun_mul hc).const_mul (2*a)
  have hj := (hc.fun_mul hc).const_mul (a^2)
  have h : integralX p (fun s => 2*a*(g s*basis p k s) - a^2*(basis p k s*basis p k s)) ≤
      integralX p (fun s => g s ^ 2) := by
    have hl := spatial_le p hL
    exact intervalIntegral.integral_mono_on hl ((hi.sub hj).intervalIntegrable_of_Icc hl)
      ((hg.fun_pow 2).intervalIntegrable_of_Icc hl)
      (fun s _ => by nlinarith [sq_nonneg (g s - a*basis p k s)])
  rw [integralX_sub p hL hi hj,integralX_const_mul,integralX_const_mul,ha,hb] at h
  change a^2 * p.L ≤ _
  linarith

theorem Budget.fast_lipschitz (h : Budget l b C p.R) (hl : 1 ≤ l) :
    LipschitzOnWith ⟨C,h.2.1.le⟩ p.R.f (closedBall (0 : ℝ × ℝ × ℝ) b) := by
  apply (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
  · exact fun x hx => (h.2.2.1 x hx).1.differentiableAt (by simp)
  intro x hx
  change ‖fderiv ℝ p.R.f x‖ ≤ C
  rw [← norm_iteratedFDeriv_one]
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h.2.2.2 x hx 1 hl)

theorem lower_axis (hh : 0 ≤ p.h) (k : ℕ) :
    lower p 0 (axis k) = (q p k)^(-p.h/2) • axis k := by
  apply eq_of_coords
  intro j
  by_cases hj : j = k <;> simp [lower_zero_apply p hh, coeff,hj]

theorem fast_mode_bound (hh : 1/2 < p.h) (hL : 0 < p.L)
    {V : Set (ℝ × ℝ × ℝ)} (hK : LipschitzOnWith K p.R.f V)
    (hy : ∀ s ∈ spatial p, values p e y s ∈ V) (hz : ∀ s ∈ spatial p, values p e z s ∈ V)
    (hs : y.snd = z.snd) (k : ℕ) :
    (q p k)^(-p.h/2) * |mode p p.R.f e y k - mode p p.R.f e z k| ≤
      (K:ℝ)*‖lower p 0 (y.fst-z.fst)‖ := by
  have hv (x : E) (hx : ∀ s ∈ spatial p, values p e x s ∈ V) :
      ContinuousOn (atField p p.R.f e x) (spatial p) :=
    hK.continuousOn.comp (values_at_continuous hh hL _ _).continuousOn (fun s hs => hx s hs)
  have cy := hv y hy
  have cz := hv z hz
  have hb := single_bessel hL (cy.sub cz) k
  have hl := spatial_le p hL
  have hu : integralX p (fun s => ((atField p p.R.f e y - atField p p.R.f e z) s)^2) ≤
      integralX p (fun s => (K:ℝ)^2 * (field p (y.fst - z.fst) s)^2) := by
    apply intervalIntegral.integral_mono_on hl (((cy.sub cz).fun_pow 2).intervalIntegrable_of_Icc hl)
      ((continuous_const.mul ((continuous_field p hh hL _).fun_pow 2)).intervalIntegrable _ _)
    intro s ht
    have hi := field_diff_sq hK (hy s ht) (hz s ht)
    rw [hs,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hi
    simp only [Pi.mul_apply,field_sub p hh hL]
    exact hi
  rw [integralX_const_mul,integralX_sq p hh hL,← mul_assoc] at hu
  rw [← abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),← abs_mul,mul_sub,
    mode_scalar,mode_scalar,← scalarMode_sub p hL cy cz]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (mul_le_mul_iff_left₀ hL).mp (hb.trans hu)

theorem changed_axis (x : E) (k : ℕ) (a : ℝ) :
    (x + pt (a • axis k) 0).fst - x.fst = a • axis k := add_sub_cancel_left _ _

theorem raise_axis_bound (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hχ : Cutoff p.χ) (hk : ProfileBound p.χ K) (hd : 0 < p.d)
    (h : Budget l b C p.R) (hl : 1 ≤ l) {t : ℝ}
    (hr : ∀ x s, values p e (cutPoint p e t x) s ∈ closedBall 0 b) (x : E) (k : ℕ) (a : ℝ) :
    |mode p p.R.f e (cutPoint p e t (x + pt (a • axis k) 0)) k -
      mode p p.R.f e (cutPoint p e t x) k| ≤ C*(1+4*(K:ℝ))*|a| := by
  let y := x + pt (a • axis k) 0
  have hs : (cutPoint p e t y).snd = (cutPoint p e t x).snd := by simp [y,cutPoint]
  have h₁ := fast_mode_bound hh hL (h.fast_lipschitz hl)
    (fun s _ => hr y s) (fun s _ => hr x s) hs k
  have h₂ := cut_lipschitz hχ hk hd (s := 0) (by linarith) y.fst x.fst
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ h.2.1.le)
  have hq := Real.rpow_pos_of_pos (q_pos p k) (-p.h/2)
  rw [show y.fst - x.fst = _ from changed_axis x k a,lower_smul (show 0 ≤ p.h by linarith),
    lower_axis (show 0 ≤ p.h by linarith),norm_smul,norm_smul,norm_axis,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hq] at h₃
  exact (mul_le_mul_iff_right₀ hq).mp (h₃.trans (le_of_eq (by change C*_ = _; ring)))


end FoldManifolds
