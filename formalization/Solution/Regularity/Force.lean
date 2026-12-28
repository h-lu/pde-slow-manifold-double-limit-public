module
public import Solution.Regularity.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform mode estimates for both projected equations and the reduced load
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

def waveForce (p : Data) (n : ℕ) (F : Scalar) (e : ℝ) (w : E) :=
  Q (P n (composeX p F e w))

def waveScale (p : Data) (l : ℕ) (b C : ℝ) := 1 + compositionLip p b C l

theorem waveScale_pos (p : Data) (l : ℕ) (b C : ℝ) :
    0 < waveScale p l b C := add_pos_of_pos_of_nonneg one_pos (compositionLip_nonneg _ _ _ _)

theorem FieldBox.fst_bound (ha : 1 ≤ K) (hw : FieldBox K b e w) : ‖w.fst‖ ≤ b :=
  (le_mul_of_one_le_left (norm_nonneg _) ha).trans hw.1

theorem FieldBox.snd_bound (ha : 1 ≤ K) (hw : FieldBox K b e w) : ‖w.snd‖ ≤ b :=
  (le_mul_of_one_le_left (norm_nonneg _) ha).trans hw.2.1

theorem region_mean (hK : 0 ≤ K) (hw : w ∈ fieldRegion K b e) :
    flatPair (aMean w) (bMean w) ∈ fieldRegion K b e := by
  refine ⟨?_,?_,hw.2.2⟩
  · rw [flatPair,pt_fst,norm_flat]
    exact (mul_le_mul_of_nonneg_left (coord_le _ _) hK).trans_lt hw.1
  · rw [flatPair,pt_snd,norm_flat]
    exact (mul_le_mul_of_nonneg_left (coord_le _ _) hK).trans_lt hw.2.1

theorem waveForce_row (hw : Regular p e w) (hf : F ∈ ({p.R.f,p.R.g} : Set Scalar))
    (n j : ℕ) :
    waveForce p n F e w j = if j = 0 then 0 else if keeps n j then mode p F e w j else 0 := by
  have hm : Memℓp (mode p F e w) 2 := by
    rcases hf with h|h
    · exact h.symm ▸ hw.1
    · exact (mem_singleton_iff.mp h).symm ▸ hw.2.1
  rw [waveForce,Q_apply,P_apply,composeX,pack_apply hm]

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem field_reg (hw : w ∈ fieldRegion K b e) : Regular p e w :=
  (fieldRegion_box hw).regular h.order h.length h.alg h.budget
    (h.jets.trans (by exact_mod_cast Nat.le_succ _))

theorem wave_load (hf : ScalarBudget (l+1) b C F) (hw : w ∈ fieldRegion K b e) (n : ℕ) :
    ‖waveForce p n F e w‖ ≤ compositionLip p b C l*waveSize w := by
  refine (projected_Q_flat n _ (F (aMean w,bMean w,e))).trans ?_
  rw [← composeX_flat h.order h.length]
  exact (h.strong_lip hf hw (region_mean (zero_le_one.trans h.alg.1) hw)).trans
    (mul_le_mul_of_nonneg_left (wave_bound w) (compositionLip_nonneg _ _ _ _))

theorem wave_row (hf : F ∈ ({p.R.f,p.R.g} : Set Scalar)) (hw : w ∈ fieldRegion K b e)
    (hx : RowSmooth p D₀ w.fst) (hy : RowSmooth p D₀ w.snd) (n j : ℕ) :
    |waveForce p n F e w j| ≤ smoothCost p C D₀ (l+1) * firstWeights p j := by
  have hb : ScalarBudget (l+1) b C F := by
    rcases hf with a|a
    · exact a.symm ▸ h.budget.scalar.1
    · exact (mem_singleton_iff.mp a).symm ▸ h.budget.scalar.2
  have hm := (fieldRegion_box hw).smooth_mode h.order h.length h.alg hb
    (by push_cast; linarith [h.jets]) hx hy j
  rw [waveForce_row (h.field_reg hw) hf]
  split_ifs <;> first | exact hm | rw [abs_zero]; exact (abs_nonneg _).trans hm

end ForceJets

end FoldManifolds

