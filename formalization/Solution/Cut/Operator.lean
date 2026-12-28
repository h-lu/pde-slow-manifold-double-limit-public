module
public import Solution.Cut.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembly of the cutoff differential in the full Hilbert space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s t e : ℝ} {n j l : ℕ} {x y z : X}

def cutVariation (p : Data) (x z : X) := pack fun j => cutRowD p x j z

variable (hχ : Cutoff p.χ) (hd : 0 < p.d)
include hχ hd

theorem cutVariation_le (h : RadialBound p M) (x z : X) (j : ℕ) :
    |cutRowD p x j z| ≤ |(absX z + (M*‖z‖) • activeMask p x) j| := by
  refine (cutRowD_bound h hχ hd x z j).trans ?_
  rw [lp.coeFn_add,Pi.add_apply,absX_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  exact le_abs_self _

theorem cutVariation_apply (x z : X) (j : ℕ) :
    cutVariation p x z j = cutRowD p x j z := by
  obtain ⟨M,h⟩ := radialCut_jets hχ hd 2
  apply pack_apply
  apply (lp.memℓp (absX z + (M*‖z‖) • activeMask p x)).mono'
  exact fun j => by simpa only [Real.norm_eq_abs] using cutVariation_le hχ hd h x z j

theorem cutVariation_bound (h : RadialBound p M) (x z : X) :
    ‖cutVariation p x z‖ ≤ (1+M*(4*p.d))*‖z‖ := by
  have hm := JetBounds.nn h
  have hi : ‖cutVariation p x z‖ ≤ ‖absX z + (M*‖z‖) • activeMask p x‖ := by
    apply norm_le_of_coords
    intro j
    rw [cutVariation_apply hχ hd]
    exact cutVariation_le hχ hd h x z j
  refine (hi.trans (norm_add_le _ _)).trans ?_
  rw [norm_absX,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ M*‖z‖)]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (activeMask_bound hd x)
    (by positivity : 0 ≤ M*‖z‖)) _).trans_eq (by ring)

def cutD (hχ : Cutoff p.χ) (hd : 0 < p.d) (x : X) : X →L[ℝ] X :=
  let h := radialCut_jets hχ hd 2
  LinearMap.mkContinuous
    { toFun := cutVariation p x
      map_add' := fun u v => eq_of_coords fun j => by
        simp only [cutVariation_apply hχ hd,lp.coeFn_add,Pi.add_apply,map_add]
      map_smul' := fun c v => eq_of_coords fun j => by
        simp only [cutVariation_apply hχ hd,lp.coeFn_smul,Pi.smul_apply,map_smul,RingHom.id_apply] }
    _ (cutVariation_bound hχ hd h.choose_spec x)

theorem cutD_apply (x z : X) (j : ℕ) :
    cutD hχ hd x z j = rowFactor p x j * z j + x j * prefixSlope p x z j :=
  cutVariation_apply hχ hd x z j

theorem cut_lines : LineDerivOn (cut p) (cutD hχ hd) univ := by
  intro a v t _ j
  have hu : HasDerivAt (fun s : ℝ => a + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add a
  rw [cutD_apply hχ hd,← cutRowD_apply]
  exact (cutRowD_spec hχ _ _).comp_hasDerivAt t hu

end FoldManifolds

