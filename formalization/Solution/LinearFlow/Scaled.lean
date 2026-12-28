module
public import Solution.LinearFlow.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded heat multiplier for the elapsed time times the trajectory velocity
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s K B R : ℝ} {Y Z F G : Path} {x y : E}

def dilated (a : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  -max 0 (a j) * max 0 t * damping a t j

theorem dilated_le (a : ℕ → ℝ) (t : ℝ) (j : ℕ) : |dilated a t j| ≤ 1 := by
  have h := mul_nonneg (le_max_left (0:ℝ) (a j)) (le_max_left (0:ℝ) t)
  rw [dilated,damping,neg_mul,abs_mul,abs_neg,abs_of_nonneg h,abs_of_pos (Real.exp_pos _),
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  linarith [Real.add_one_le_exp (max 0 (a j)*max 0 t)]

def dilateHeat (p : Data) (e t : ℝ) (x : E) :=
  pt (diagonal (dilated (μ p) t) x.fst)
    (diagonal (dilated (fun j => e * μ p j) t) x.snd)

theorem dilateHeat_fst (p : Data) (e : ℝ) (ht : 0 ≤ t) (x : E) (j : ℕ) :
    (dilateHeat p e t x).fst j = -μ p j*t*Real.exp (-μ p j*t)*x.fst j := by
  simp only [dilateHeat,pt_fst,diagonal_apply (dilated_le _ _),dilated,damping,
    max_eq_right ht,max_eq_right (μ_nonneg _ _)]

theorem dilateHeat_snd (p : Data) (he : 0 ≤ e) (ht : 0 ≤ t) (x : E) (j : ℕ) :
    (dilateHeat p e t x).snd j = -(e*μ p j)*t*Real.exp (-(e*μ p j)*t)*x.snd j := by
  simp only [dilateHeat,pt_snd,diagonal_apply (dilated_le _ _),dilated,damping,
    max_eq_right ht,max_eq_right (mul_nonneg he (μ_nonneg _ _))]

theorem dilateHeat_norm (p : Data) (e t : ℝ) (x : E) : ‖dilateHeat p e t x‖ ≤ ‖x‖ := by
  have h (a : ℕ → ℝ) (y : X) : ‖diagonal (dilated a t) y‖ ≤ ‖y‖ :=
    (diagonal_norm_le (dilated_le _ _) y).trans_eq (one_mul _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (h _ _) _)

theorem dilateHeat_continuous (p : Data) (e : ℝ) :
    Continuous (fun v : ℝ × E => dilateHeat p e v.1 v.2) := by
  have hc (a : ℕ → ℝ) :=
    continuous_diagonal (dilated_le a) (fun j => by unfold dilated damping; fun_prop)
  exact pt_continuous ((hc (μ p)).comp (f := fun z : ℝ × E => (z.1, z.2.fst))
    (continuous_fst.prodMk (fastCL.continuous.comp continuous_snd)))
    ((hc (fun j => e * μ p j)).comp (f := fun z : ℝ × E => (z.1,z.2.snd))
    (continuous_fst.prodMk (slowCL.continuous.comp continuous_snd)))

def dilatedLoad (p : Data) (e l t : ℝ) (F G : Path) (r : ℝ) :=
  heatPair p e (t-r) (F r) + dilateHeat p e (t-r) (F r) +
    (r-l) • heatPair p e (t-r) (G r)

theorem dilatedLoad_integrable (p : Data) (e : ℝ) (hf : TimeCurve l u F G) (ht : t ∈ Icc l u) :
    IntervalIntegrable (dilatedLoad p e l t F G) volume l t := by
  have hi : ContinuousOn (fun r => t-r) (Icc l u) := continuousOn_const.sub continuousOn_id
  have ht₀ : ContinuousOn (fun r => r-l) (Icc l u) := continuousOn_id.sub continuousOn_const
  have hf₁ := (heatPair_continuous p e).comp_continuousOn
    (f := fun r => (t-r,F r)) (hi.prodMk hf.value)
  have hf₂ := (dilateHeat_continuous p e).comp_continuousOn
    (f := fun r => (t-r,F r)) (hi.prodMk hf.value)
  have hg := (heatPair_continuous p e).comp_continuousOn
    (f := fun r => (t-r,G r)) (hi.prodMk hf.speed)
  have hc : ContinuousOn (dilatedLoad p e l t F G) (Icc l u) :=
    (hf₁.add hf₂).add (ht₀.smul hg)
  exact (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

theorem Heat.scaled_velocity {x d : ℝ} {f g v : ℝ → ℝ}
    (hv : Heat d l u v g) (hc : ContinuousOn v (Icc l u)) (hf : TimeCurve l u f g)
    (h₀ : v l = -d*x + f l) (ht : t ∈ Icc l u) :
    (t-l)*v t = -d*(t-l)*Real.exp (-d*(t-l))*x +
      ∫ r in l..t, Real.exp (-d*(t-r))*f r +
        -d*(t-r)*Real.exp (-d*(t-r))*f r + (r-l)*(Real.exp (-d*(t-r))*g r) := by
  let W := fun r => Real.exp (-d*(t-r))*((t-l)*v r + (r-t)*f r)
  have hK : ContinuousOn (fun r => Real.exp (-d*(t-r))) (Icc l u) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).rexp
  have hD : TimeCurve l u W (fun r => Real.exp (-d*(t-r))*f r +
        -d*(t-r)*Real.exp (-d*(t-r))*f r + (r-l)*(Real.exp (-d*(t-r))*g r)) := by
    refine ⟨hK.mul ((hc.const_mul _).add ((continuousOn_id.sub continuousOn_const).mul hf.value)),
      ((hK.mul hf.value).add (((continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id)).mul hK).mul hf.value)).add
        ((continuousOn_id.sub continuousOn_const).mul (hK.mul hf.speed)),fun r hr => ?_⟩
    convert (((hasDerivAt_id' r).const_sub t).const_mul (-d)).exp.mul
      (((hv.ode hf.speed hr).const_mul (t-l)).add
        (((hasDerivAt_id' r).sub_const t).mul (hf.derive _ hr))) using 1
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  rw [hD.ftc ht]
  simp only [W,h₀,sub_self,mul_zero,zero_mul,Real.exp_zero,one_mul,add_zero]
  ring


end FoldManifolds
