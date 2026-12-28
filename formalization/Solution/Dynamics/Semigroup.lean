module
public import Solution.Dynamics.Diagonal
public import Solution.Dynamics.CutUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-speed heat semigroup and continuous Duhamel integrals
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l u t e : ℝ}

/-- The extension by the identity to negative elapsed time is used only for continuity. -/
def damping (a : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  Real.exp (-max 0 (a j) * max 0 t)

theorem damping_le (a : ℕ → ℝ) (t : ℝ) (j : ℕ) : |damping a t j| ≤ 1 := by
  rw [damping,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) (le_max_left _ _)

def heatPair (p : Data) (e t : ℝ) (y : E) : E :=
  pt (diagonal (damping (μ p) t) y.fst)
    (diagonal (damping (fun j => e * μ p j) t) y.snd)

theorem heatPair_fst (p : Data) (e : ℝ) (ht : 0 ≤ t) (y : E) (j : ℕ) :
    (heatPair p e t y).fst j = Real.exp (-μ p j*t) * y.fst j := by
  simp only [heatPair,pt_fst,diagonal_apply (damping_le _ _),damping,max_eq_right ht,
    max_eq_right (μ_nonneg _ _)]

theorem heatPair_snd (p : Data) (he : 0 ≤ e) (ht : 0 ≤ t) (y : E) (j : ℕ) :
    (heatPair p e t y).snd j = Real.exp (-(e*μ p j)*t) * y.snd j := by
  simp only [heatPair,pt_snd,diagonal_apply (damping_le _ _),damping,max_eq_right ht,
    max_eq_right (mul_nonneg he (μ_nonneg _ _))]

@[simp] theorem heatPair_zero (p : Data) (e : ℝ) (y : E) : heatPair p e 0 y = y := by
  apply pt_ext <;> apply eq_of_coords <;> intro j <;>
    simp [heatPair,diagonal_apply (damping_le _ _),damping]

theorem heatPair_sub (p : Data) (e t : ℝ) (y z : E) :
    heatPair p e t (y-z) = heatPair p e t y - heatPair p e t z :=
  pt_ext (diagonal_sub (damping_le _ _) _ _) (diagonal_sub (damping_le _ _) _ _)

theorem heatPair_norm (p : Data) (e t : ℝ) (y : E) : ‖heatPair p e t y‖ ≤ ‖y‖ := by
  have h (a : ℕ → ℝ) (x : X) : ‖diagonal (damping a t) x‖ ≤ ‖x‖ :=
    (diagonal_norm_le (damping_le _ _) x).trans_eq (one_mul _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (h _ _) _)

theorem heatPair_continuous (p : Data) (e : ℝ) :
    Continuous (fun v : ℝ × E => heatPair p e v.1 v.2) := by
  have hc (a : ℕ → ℝ) := continuous_diagonal (damping_le a) (fun j => by unfold damping; fun_prop)
  exact pt_continuous ((hc (μ p)).comp (f := fun z : ℝ × E => (z.1, z.2.fst))
    (continuous_fst.prodMk (fastCL.continuous.comp continuous_snd)))
    ((hc (fun j => e * μ p j)).comp (f := fun z : ℝ × E => (z.1,z.2.snd))
    (continuous_fst.prodMk (slowCL.continuous.comp continuous_snd)))

def duhamel (p : Data) (e l : ℝ) (y : E) (F : Path) : Path := fun t =>
  heatPair p e (t-l) y + ∫ r in l..t, heatPair p e (t-r) (F r)

@[simp] theorem duhamel_initial (p : Data) (e l : ℝ) (y : E) (F : Path) :
    duhamel p e l y F l = y := by simp [duhamel]

theorem heatPair_integrable (p : Data) (e t l u : ℝ) {F : Path} (hf : Continuous F) :
    IntervalIntegrable (fun r => heatPair p e (t-r) (F r)) volume l u :=
  ((heatPair_continuous p e).comp
    ((continuous_const.sub continuous_id').prodMk hf)).intervalIntegrable _ _

theorem duhamel_continuous (p : Data) (e l : ℝ) (y : E) {F : Path} (hf : Continuous F) :
    Continuous (duhamel p e l y F) := by
  have hc : Continuous (Function.uncurry (fun t r => heatPair p e (t-r) (F r))) :=
    (heatPair_continuous p e).comp (f := fun z : ℝ × ℝ => (z.1 - z.2,F z.2))
      ((continuous_fst.sub continuous_snd).prodMk (hf.comp continuous_snd))
  exact ((heatPair_continuous p e).comp (f := fun r : ℝ => (r-l,y))
    ((continuous_id'.sub continuous_const).prodMk continuous_const)).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_id')


end FoldManifolds
