module
public import Solution.Cut.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of the high-frequency restriction under differentiation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

theorem TailOnly.prefix {v : X} (hv : TailOnly j v) (hk : k < j) : P (k+1) v = 0 := by
  refine eq_of_coords fun l => ?_
  rw [P_apply]
  split
  next hl => exact hv l (by unfold keeps pde at hl; omega)
  next => rfl

theorem TailOnly.cutD {v : X} (hv : TailOnly j v) (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (u : X) : TailOnly j (FoldManifolds.cutD hχ hd u v) := by
  intro k hk
  rw [cutD_apply hχ hd,prefixSlope,hv.prefix hk,map_zero,hv _ hk,mul_zero,mul_zero,zero_add]

theorem HighPair.cutDiff (hv : HighPair j z.2) (hz : z.1 = 0) (hχ : Cutoff p.χ)
    (hd : 0 < p.d) (e : ℝ) (x : E) : HighPair j (FoldManifolds.cutDiff p e x z) := by
  rw [cutDiff_apply hχ hd,hz,mul_zero,flat_zero,zero_add]
  exact ⟨hv.1.cutD hχ hd x.fst,hv.2.cutD hχ hd x.snd⟩

theorem HighPair.sub (hx : HighPair j x) (hy : HighPair j y) : HighPair j (x-y) := by
  exact ⟨fun l hl => by rw [fast_sub,lp.coeFn_sub,Pi.sub_apply,hx.1 _ hl,hy.1 _ hl,sub_self],
    fun l hl => by rw [slow_sub,lp.coeFn_sub,Pi.sub_apply,hx.2 _ hl,hy.2 _ hl,sub_self]⟩

namespace WeakOrders
variable (h : WeakOrders p i a₁ a₂)
include h

theorem reaction_change_remote (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hl : p.h ≤ l) (hf : ScalarBudget (l+2) b C F)
    (hx : x ∈ fieldRegion K b e) (hy : y ∈ fieldRegion K b e) {v : E} (hk : 2*k ≤ j) (hv : HighPair j v) :
    |lower p i (compositionD hh hL F e x v - compositionD hh hL F e y v) k| ≤
      2 * remoteScale p k * (compositionLip p b C l * ‖obs p a₁ (x-y)‖) * ‖obs p a₂ v‖ := by
  have H (d : BoxPoint) (hd : ‖d‖ = 1) (u : X) (ht' : TailOnly j u) (hu : ‖lower p a₂ u‖ ≤ ‖obs p a₂ v‖) :
      |lower p i (mulX p (composeX p (partialScalar F d) e x -
          composeX p (partialScalar F d) e y) u) k| ≤
        remoteScale p k * (compositionLip p b C l * ‖obs p a₁ (x-y)‖) * ‖obs p a₂ v‖ := by
    have ht := composeX_lower hh hL ha (hf.partial hd) hl h.left hx hy
    have h₀ := (remoteScale_pos p k).le
    exact (h.remote hh hL hk ht' _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ht h₀)
      hu (norm_nonneg _) (mul_nonneg h₀ ((norm_nonneg _).trans ht)))
  rw [compositionD_apply,compositionD_apply,add_sub_add_comm,← mulX_sub_left hh hL,
    ← mulX_sub_left hh hL,lower_add p h.output.2,lp.coeFn_add,Pi.add_apply,two_mul,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (H eU norm_eU _ hv.1 (obs_fst_bound _ _ v))
    (H eV norm_eV _ hv.2 (obs_snd_bound _ _ v)))

end WeakOrders

end FoldManifolds

