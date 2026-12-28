module
public import Solution.Window.Cutoff
public import Solution.Spectral.Maps
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A dimension-independent Lipschitz bound for the radial cutoff profile
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {χ : ℝ → ℝ} {K : NNReal}

def profile (χ : ℝ → ℝ) (a : ℝ) := χ (a^2)

theorem Cutoff.profile_clip (h : Cutoff χ) (a : ℝ) :
    profile χ (min a 2) = profile χ a := by
  rcases le_total a 2 with ha|ha
  · rw [min_eq_left ha]
  rw [min_eq_right ha,profile,profile,(h.2 _).2.2 (by norm_num),
    (h.2 _).2.2 (by nlinarith)]

def ProfileBound (χ : ℝ → ℝ) (K : NNReal) :=
  ∀ a ≥ 0, ∀ b ≥ 0, |profile χ a - profile χ b| ≤ (K:ℝ)*|a-b|

theorem Cutoff.profile_bound (h : Cutoff χ) : ∃ K, ProfileBound χ K := by
  have hc : ContDiff ℝ ∞ (profile χ) := h.1.comp (contDiff_id.pow 2)
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc 0 2) isCompact_Icc
  refine ⟨K,?_⟩
  intro a ha b hb
  have hm := hK.dist_le_mul (min a 2) (by exact ⟨le_min ha (by norm_num),min_le_right _ _⟩)
    (min b 2) (by exact ⟨le_min hb (by norm_num),min_le_right _ _⟩)
  rw [h.profile_clip,h.profile_clip,Real.dist_eq,Real.dist_eq] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))) K.coe_nonneg)

def rowFactor (p : Data) (x : X) (j : ℕ) := p.χ (‖P (j+1) x‖^2 / p.d^2)

theorem rowFactor_diff (hK : ProfileBound p.χ K) (hd : 0 < p.d) (x y : X) (j : ℕ) :
    |rowFactor p x j - rowFactor p y j| ≤ ((K:ℝ)/p.d)*‖P (j+1) (x-y)‖ := by
  have h := hK (‖P (j+1) x‖/p.d) (by positivity) (‖P (j+1) y‖/p.d) (by positivity)
  rw [profile,profile,div_pow,div_pow,← sub_div,abs_div,abs_of_pos hd] at h
  rw [P_sub,div_mul_eq_mul_div,mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (abs_norm_sub_norm_le _ _) hd.le) K.coe_nonneg)

def mask (p : Data) (x : X) := pack fun j =>
  if ‖P (j+1) x‖ < 2*p.d then |x j| else 0

theorem mask_apply (p : Data) (x : X) (j : ℕ) :
    mask p x j = if ‖P (j+1) x‖ < 2*p.d then |x j| else 0 := by
  apply pack_apply
  apply (lp.memℓp x).mono'
  intro k
  split <;> simp [Real.norm_eq_abs]

theorem mask_nonneg (p : Data) (x : X) (j : ℕ) : 0 ≤ mask p x j := by
  rw [mask_apply]
  split <;> simp

theorem norm_mask (hd : 0 < p.d) (x : X) : ‖mask p x‖ ≤ 2*p.d := by
  apply le_of_sq_le_sq _ (by positivity)
  refine le_of_tendsto (hasSum_sq (mask p x)) (Eventually.of_forall fun s => ?_)
  let A := s.filter fun j => ‖P (j+1) x‖ < 2*p.d
  have he : ∑ j ∈ s, (mask p x j)^2 = ∑ j ∈ A, (x j)^2 := by
    simp [mask_apply,A,Finset.sum_filter,ite_pow]
  rw [he]
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h, sq_nonneg]
  let m := A.max' h
  have hm : ‖P (m+1) x‖ < 2*p.d := (Finset.mem_filter.mp (A.max'_mem h)).2
  refine le_trans ?_ ((sum_sq_le (P (m+1) x) A).trans
    (pow_le_pow_left₀ (norm_nonneg _) hm.le 2))
  exact Finset.sum_le_sum fun j hj => by
    rw [P_apply,ite_eq_left (show keeps (m+1) j from .inr (Nat.lt_succ_of_le (A.le_max' j hj)))]


end FoldManifolds
