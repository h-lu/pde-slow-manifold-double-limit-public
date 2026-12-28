module
public import Solution.Cut.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Change of the full reaction differential with one observed input
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

def fullLip (p : Data) (l : ℕ) (b C : ℝ) :=
  compositionLip p b C l * (1+cutConstant p.χ)

def jacLip (p : Data) (l : ℕ) (b C M : ℝ) :=
  compositionLip p b C l * (2*cutSecond p M) +
  2*productScale p * cutLip p l b C * (1+cutConstant p.χ)

def jacRemote (p : Data) (l : ℕ) (b C M : ℝ) :=
  2*compositionBound p b C l * (2*cutSecond p M) +
  2 * cutLip p l b C * (1+cutConstant p.χ)


namespace ForceJets
variable (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C F)
  (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)

include h

theorem jacLip_nn : 0 ≤ jacLip p l b C M := by
  have := h.second_nn
  have := compositionLip_nonneg p b C l
  have := cutConstant_nonneg p.χ
  have := productScale_nonneg p
  have := cutLip_nonneg p l b C
  unfold jacLip; positivity

theorem jacRemote_nn : 0 ≤ jacRemote p l b C M := by
  have := h.second_nn
  have := cutConstant_nonneg p.χ
  have := cutLip_nonneg p l b C
  unfold jacRemote compositionBound; positivity

include hf he ht
variable (he' : e ≤ 1)
include he'

theorem jac_bound (hi : i ∈ Icc (-p.h) p.h) (x : E) (z : ℝ × E) :
    ‖lower p i (jac p F e t x z)‖ ≤ fullLip p l b C * orderSize p i z := by
  rw [h.jac_apply hf he ht,fullLip,mul_assoc]
  exact (compositionD_lower h.order h.length h.alg hf.restrict h.jets hi (h.mem he ht x) _).trans
    (mul_le_mul_of_nonneg_left (cutDiff_bound h.cutoff h.scale ⟨he.1,he'⟩ hi.2 _ _)
      (compositionLip_nonneg _ _ _ _))

theorem jac_change (hi : WeakOrders p i a₁ a₂) (x y : E) (z : ℝ × E) :
    ‖lower p i (jac p F e t x z - jac p F e t y z)‖ ≤
      jacLip p l b C M * ‖obs p a₁ (x-y)‖ * orderSize p a₂ z := by
  have h₀ := compositionLip_nonneg p b C l
  have h₁ := productScale_nonneg p
  have h₂ := cutConstant_nonneg p.χ
  let L := compositionD h.order h.length F e (cutPoint p e t x)
  rw [h.jac_apply hf he ht,h.jac_apply hf he ht]
  rw [← sub_add_sub_cancel _ (L (cutDiff p e y z)),← map_sub,lower_add p hi.output.2]
  have ha := (compositionD_lower h.order h.length h.alg hf.restrict h.jets
    hi.output (h.mem he ht x) _).trans (mul_le_mul_of_nonneg_left
      (hi.cut_change h.cutoff h.scale h.radial e x y z) h₀)
  have hb := (hi.reaction_change h.order h.length h.alg h.jets hf (h.mem he ht x) (h.mem he ht y)
    (cutDiff p e y z)).trans (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cutPoint_lipschitz h.cutoff h.scale hi.left.2 e t x y) h₀) (by positivity))
      (cutDiff_bound h.cutoff h.scale ⟨he.1,he'⟩ hi.right.2 y z)
      (norm_nonneg _) (by positivity))
  exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by unfold jacLip cutLip; ring)

theorem jac_remote (hi : WeakOrders p i a₁ a₂) (hk : 2*k ≤ j) (x y : E) (z : ℝ × E)
    (hz : z.1 = 0) (hv : HighPair j z.2) :
    |lower p i (jac p F e t x z - jac p F e t y z) k| ≤
      remoteScale p k * jacRemote p l b C M * ‖obs p a₁ (x-y)‖ * orderSize p a₂ z := by
  have h₀ := compositionLip_nonneg p b C l
  have h₁ := remoteScale_pos p k
  have h₂ := cutConstant_nonneg p.χ
  let L := compositionD h.order h.length F e (cutPoint p e t x)
  rw [h.jac_apply hf he ht,h.jac_apply hf he ht]
  rw [← sub_add_sub_cancel _ (L (cutDiff p e y z)),← map_sub,lower_add p hi.output.2,
    lp.coeFn_add,Pi.add_apply]
  have hv' := hv.cutDiff hz h.cutoff h.scale e
  have ha := (compositionD_remote h.order h.length h.alg hf.restrict h.jets hi.output
    (h.mem he ht x) hk ((hv' x).sub (hv' y))).trans (mul_le_mul_of_nonneg_left
      (hi.cut_change h.cutoff h.scale h.radial e x y z) (remoteLip_nonneg _ _ _ _ _))
  have hb := (hi.reaction_change_remote h.order h.length h.alg h.jets hf (h.mem he ht x)
    (h.mem he ht y) hk (hv' y)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cutPoint_lipschitz h.cutoff h.scale hi.left.2 e t x y)
        h₀) (by positivity)) (cutDiff_bound h.cutoff h.scale ⟨he.1,he'⟩ hi.right.2 y z)
      (norm_nonneg _) (by positivity))
  exact ((abs_add_le _ _).trans (add_le_add ha hb)).trans_eq
    (by unfold jacRemote cutLip remoteLip; ring)

end ForceJets

end FoldManifolds

