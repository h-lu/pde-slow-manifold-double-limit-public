module
public import Solution.PulseMove.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A relative time modulus independent of the least singular value
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}

def moveCost (L : ℝ) := (2+4*L)*Real.exp 1

namespace ColumnMotion
variable (h : ColumnMotion p e L Y F)
include h

theorem shift (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e))
    (ha : a ∈ Ioc 0 1) (h₀ : past p e ≤ 0)
    (hr : rootRate p e L*(2*a) ≤ 1) (hd : |s-t| ≤ a^2) :
    ‖Y s-Y t‖ ≤ moveCost L*a*‖Y t‖ := by
  have hi : past p e ≤ min t s-a := by linarith [le_min ht.1 hs.1,ha.2]
  have hu := max_le ht.2.le hs.2.le
  have ha' : a^2 ≤ a := by nlinarith [ha.1,ha.2]
  have hw : min t s-a ≤ max t s := (sub_le_self _ ha.1.le).trans min_le_max
  have hv (r) (hx : r ∈ Icc (min t s-a) (max t s)) :
      ‖Y r‖ ≤ Real.exp 1 * ‖Y t‖ := by
    refine (h.from_hit ⟨h₀.trans (zero_le_one.trans ht.1),ht.2.le⟩
      (Icc_subset_Icc hi hu hx)).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left ?_ (rootRate_nn p h.rate.le h.lip)).trans hr)) (norm_nonneg _)
    refine abs_sub_le_iff.mpr ⟨?_,?_⟩
    · linarith only [hx.2,max_le (show t ≤ t+a by linarith [ha.1])
        (show s ≤ t+a by linarith [(abs_le.mp hd).2]),ha.1]
    · linarith only [hx.1,le_min (show t-a ≤ t by linarith [ha.1])
        (show t-a ≤ s by linarith [(abs_le.mp hd).1])]
  refine (h.dyn.interior h.rate.le ha hi hu hd (hv _ (left_mem_Icc.mpr hw))
    (fun r hx => (h.size r (Icc_subset_Icc hi hu hx)).trans
      (mul_le_mul_of_nonneg_left (hv r hx) h.lip))).trans_eq ?_
  unfold moveCost
  ring

end ColumnMotion

end FoldManifolds

