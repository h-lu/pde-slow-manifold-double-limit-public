module
public import Solution.Relaxation.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak increments of the heat flow down to the entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

theorem exponent_range (hh : 1/2 < p.h) : exponent p ∈ Icc (1/2:ℝ) (2/3) := by
  unfold exponent βh
  refine ⟨le_min ?_ (by norm_num), min_le_right _ _⟩
  split
  · norm_num
  exact le_min hh.le (by norm_num)

theorem exponent_top (p : Data) : exponent p ≤ 2/3 := min_le_right _ _

theorem exponent_linear (hh : 1/2 < p.h) : exponent p ∈ Ioc 0 1 :=
  ⟨exponent_pos hh,(exponent_top p).trans (by norm_num)⟩

def roughOrder (p : Data) := p.h - 2*exponent p

theorem roughOrder_le (hh : 1/2 < p.h) : roughOrder p ≤ p.h := by
  unfold roughOrder; linarith [exponent_pos hh]

theorem roughOrder_low (hh : 1/2 < p.h) : p.h-2 ≤ roughOrder p := by
  unfold roughOrder; linarith [(exponent_linear hh).2]

theorem exponent_sq (hh : 1/2 < p.h) (ht : 0 ≤ t) :
    (t^(exponent p))^2 ≤ t+t^2 := by
  have hl := exponent_range hh
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,Real.zero_rpow (exponent_pos hh).ne']; norm_num
  rw [← Real.rpow_mul_natCast ht.le]
  rcases le_total t 1 with hi|hi
  · refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    convert Real.rpow_le_rpow_of_exponent_ge ht hi
      (show 1 ≤ exponent p * (↑(2:ℕ):ℝ) by norm_num; linarith [hl.1]) using 1
    rw [Real.rpow_one]
  · refine le_add_of_nonneg_of_le ht.le ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hi (by norm_num; linarith [hl.2])

theorem unit_rpow (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Ioc (0:ℝ) 1) :
    t ≤ t^a := by
  rcases ht.1.eq_or_lt with he|he
  · exact he.symm.trans_le (Real.rpow_nonneg ht.1 _)
  exact (Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge he ht.2 ha.2)

theorem delay_linear (hh : 1/2 < p.h) (he : e ∈ Icc (0:ℝ) 1) :
    e ≤ delay p e := unit_rpow he (exponent_linear hh)

theorem exp_gap (ht : 0 ≤ t) (ha : a ∈ Ioc (0:ℝ) 1) :
    |Real.exp (-t)-1| ≤ t^a := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  rcases le_total t 1 with hh|hh
  · exact le_trans (by linarith [Real.add_one_le_exp (-t)]) (unit_rpow ⟨ht,hh⟩ ha)
  exact le_trans (by linarith [Real.exp_pos (-t)]) (Real.one_le_rpow hh ha.1.le)

theorem heat_change (p : Data) (ht : 0 ≤ t) (ha : a ∈ Ioc (0:ℝ) 1) (x : X) :
    ‖lower p (p.h-2*a) (fieldHeat (μ p) t x - x)‖ ≤ t^a * ‖x‖ := by
  refine norm_le_of_coords_mul (Real.rpow_nonneg ht _) (fun j => ?_)
  rw [lower_coord p (by linarith [ha.1]),lp.coeFn_sub,Pi.sub_apply,
    fieldHeat_apply (μ_nonneg p) ht,show (p.h-2*a-p.h)/2 = -a by ring,
    ← sub_one_mul,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (q_pos _ _) _),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [neg_mul,Real.rpow_neg (q_pos _ _).le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos (q_pos _ _) _),
    ← Real.mul_rpow (q_pos _ _).le ht]
  have hm := μ_nonneg p j
  exact (exp_gap (mul_nonneg hm ht) ha).trans (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht) ha.1.le)

theorem Diffusion.weak_change (h : Diffusion (μ p) 0 u f g) (ha : a ∈ Ioc (0:ℝ) 1)
    (hg : ∀ s ∈ Icc 0 u, ‖g s‖ ≤ B) (ht : t ∈ Icc 0 u) (hs : s ∈ Icc 0 t) :
    ‖lower p (p.h-2*a) (f s-f t)‖ ≤ (t-s)^a * ‖f s‖ + B*(t-s) := by
  have ho : p.h-2*a ≤ p.h := by linarith [ha.1]
  have hn := sub_nonneg.mpr hs.2
  have hd := (h.restrict hs.1 hs.2 ht.2).integral (μ_nonneg p) (right_mem_Icc.mpr hs.2)
  rw [lower_sub p ho,norm_sub_rev,← lower_sub p ho,hd,add_sub_right_comm,lower_add p ho]
  refine (norm_add_le _ _).trans (add_le_add (heat_change _ hn ha _) ?_)
  refine (norm_lower_le _ ho _).trans ?_
  nth_rw 1 [← abs_of_nonneg hn]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hs.2]
  intro v hv
  have hi := fieldHeat_decay le_rfl (μ_nonneg p) (sub_nonneg.mpr hv.2) (g v)
  rw [neg_zero,zero_mul,Real.exp_zero,one_mul] at hi
  exact hi.trans (hg _ ⟨hs.1.trans hv.1.le,hv.2.trans ht.2⟩)


end FoldManifolds
