module
public import Solution.Duration.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the normalized lifted chart and its range inverse
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M R L t r δ d H c a u s T : ℝ}
  {S : Family} {y z v w : W} {x x' h : D} {V : Set D} {A B : Col}

def rescaled (S : Family) (e : ℝ) (n : ℕ) := rescaleTime (sectionTime S e n)
def rescaleCost (p : Data) (e K c : ℝ) := stretchCost (p.ρ/K) (horizon p e) (K/c)

theorem phi_formula (S : Family) (e : ℝ) (n : ℕ) :
    phi n (S.m e n) = lifted S e n ∘ rescaled S e n := rfl

theorem Controlled.precompose {U : Set D} {f : Chart} {g : D → D}
    (h : Controlled K f V) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hi : MapsTo g U V) (hd : ∀ x ∈ U, ContDiffAt ℝ 1 g x)
    (hb : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ C * ‖g x-g y‖ ∧ ‖g x-g y‖ ≤ C * ‖x-y‖)
    (hg : ∀ x ∈ U, ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ g x v‖ ∧ ‖fderiv ℝ g x v‖ ≤ C * ‖v‖) :
    Controlled (C*K) (f ∘ g) U := by
  constructor
  · intro x hx y hy
    have hu := h.1 _ (hi hx) _ (hi hy)
    have hv := hb _ hx _ hy
    refine ⟨(hv.1.trans (mul_le_mul_of_nonneg_left hu.1 hc)).trans_eq ?_,
      (hu.2.trans (mul_le_mul_of_nonneg_left hv.2 hk)).trans_eq ?_⟩
    · rw [mul_assoc]; rfl
    · rw [mul_comm C K,mul_assoc]
  · intro x hx
    obtain ⟨hu,hs,hA,hB⟩ := h.2 _ (hi hx)
    have hd' := hd _ hx
    refine ⟨hu.comp x hd',?_⟩
    rw [fderiv_comp x (hu.differentiableAt one_ne_zero) (hd'.differentiableAt one_ne_zero)]
    have hm := mul_nonneg hc hk
    have hl (v : D) : ‖v‖ ≤ C*K * ‖(fderiv ℝ f (g x) ∘L fderiv ℝ g x) v‖ := by
      rw [mul_assoc]
      exact (hg x hx v).1.trans (mul_le_mul_of_nonneg_left
        ((hs.dagger_lower _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hc)
    have ht := split_of_bound hm hl
    refine ⟨ht,?_,ht.dagger_bound hm hl⟩
    rw [mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA
      (ContinuousLinearMap.opNorm_le_bound _ hc fun v => (hg _ hx v).2) (norm_nonneg _) hk)

namespace FirstFamily
variable (q : FirstFamily p e c K S)
include q

theorem cost_pos : 0 < rescaleCost p e K c := by
  have := q.nonempty
  have := q.pos
  have := q.speed
  exact lt_of_lt_of_le (by positivity : 0 < horizon p e + K/c + 1) (le_max_left _ _)

theorem rescaled_maps (n : ℕ) : MapsTo (rescaled S e n) (strip 1 p.r) (strip (horizon p e) p.r) := by
  intro x hx
  have ht := q.interval n hx.2
  exact ⟨⟨mul_nonneg hx.1.1 ht.1.le,
    (mul_le_of_le_one_left ht.1.le hx.1.2).trans ht.2.le⟩,hx.2⟩

theorem rescaled_dist (n : ℕ) (hx : x ∈ strip 1 p.r) (hy : x' ∈ strip 1 p.r) :
    ‖x-x'‖ ≤ rescaleCost p e K c * ‖rescaled S e n x-rescaled S e n x'‖ ∧
    ‖rescaled S e n x-rescaled S e n x'‖ ≤ rescaleCost p e K c * ‖x-x'‖ := by
  rw [rescaled,rescale_sub]
  refine stretch_bounds (div_pos q.level q.pos) ⟨q.lower n hx.2,(q.interval n hx.2).2.le⟩
    (div_nonneg q.pos.le q.speed.le) ?_
  rw [abs_mul,abs_of_nonneg hy.1.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hy.1.2).trans (q.duration_lip n hx.2 hy.2)

theorem rescaled_variation (n : ℕ) (hx : x ∈ strip 1 p.r) (v : D) :
    ‖v‖ ≤ rescaleCost p e K c * ‖fderiv ℝ (rescaled S e n) x v‖ ∧
    ‖fderiv ℝ (rescaled S e n) x v‖ ≤ rescaleCost p e K c * ‖v‖ := by
  rw [rescaled,rescale_derivative (q.smooth n hx.2)]
  refine stretch_bounds (div_pos q.level q.pos) ⟨q.lower n hx.2,(q.interval n hx.2).2.le⟩
    (div_nonneg q.pos.le q.speed.le) ?_
  rw [abs_mul,abs_of_nonneg hx.1.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.1.2).trans
    (ContinuousLinearMap.le_of_opNorm_le _ (q.duration_bound n hx.2) v.snd)

theorem phi_control (n : ℕ) :
    Controlled (rescaleCost p e K c*K) (phi n (S.m e n)) (strip 1 p.r) :=
  (q.control n).precompose q.pos.le q.cost_pos.le (q.rescaled_maps n)
    (fun _ hx => rescale_smooth (q.smooth n hx.2))
    (fun _ hx _ hy => q.rescaled_dist n hx hy) (fun _ hx => q.rescaled_variation n hx)

end FirstFamily



theorem rescale_distance {f g : W → ℝ} (hx : |x.fst| ≤ 1) :
    dist (rescaleTime f x) (rescaleTime g x) ≤ dist (f x.snd) (g x.snd) := by
  rw [rescaleTime,rescaleTime,fixed_time_dist,← mul_sub,abs_mul,Real.dist_eq]
  exact mul_le_of_le_one_left (abs_nonneg _) hx

theorem rescale_deriv_distance {f g : W → ℝ} (hx : |x.fst| ≤ 1)
    (hf : ContDiffAt ℝ 1 f x.snd) (hg : ContDiffAt ℝ 1 g x.snd) :
    dist (fderiv ℝ (rescaleTime f) x) (fderiv ℝ (rescaleTime g) x) ≤
      dist (f x.snd) (g x.snd) + dist (fderiv ℝ f x.snd) (fderiv ℝ g x.snd) := by
  rw [dist_eq_norm,Real.dist_eq,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have ht : |v.fst| ≤ 1 := (WithLp.norm_fst_le _ v).trans_eq hv
  have hw : ‖v.snd‖ ≤ 1 := (WithLp.norm_snd_le _ v).trans_eq hv
  rw [sub_apply,rescale_derivative hf,rescale_derivative hg,stretch,stretch,par_sub,
    sub_self,time_norm,add_sub_add_comm,← sub_mul,← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  · rw [abs_mul,← sub_apply]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans
      (((fderiv ℝ f x.snd - fderiv ℝ g x.snd).le_opNorm v.snd).trans (mul_le_of_le_one_right (norm_nonneg _) hw))


end FoldManifolds
