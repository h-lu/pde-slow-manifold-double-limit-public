module
public import Solution.Temporal.Bound
public import Solution.Attraction.Hit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An autonomous estimate for the physical time derivative on the passage
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

def actualLip (p : Data) (l : ℕ) (b C : ℝ) := (1+p.b)*compositionLip p b C l

def passageLip (p : Data) (l : ℕ) (b C : ℝ) :=
  Real.exp (actualLip p l b C)*(2*p.d+p.b+2*(|forceBound p l b C|+p.b))

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem actual_nonneg : 0 ≤ actualLip p l b C :=
  mul_nonneg (by linarith [h.entry]) (compositionLip_nonneg _ _ _ _)

theorem time_pos : 0 < passageLip p l b C :=
  mul_pos (Real.exp_pos _) (by have h₁ := h.entry; have h₂ := h.scale; positivity)

theorem actual_bound (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)
    (hs : s ∈ stepInterval p e) (n : ℕ) (x y : E) :
    ‖cutForce p n e t x-cutForce p n e s y‖ ≤
      actualLip p l b C*‖cutPoint p e t x-cutPoint p e s y‖ := by
  have hh {F : Scalar} (hf : ScalarBudget (l+1) b C F) :=
    (norm_P_le n _).trans (h.strong_lip hf (h.mem he ht x) (h.mem he hs y))
  rw [actualLip,mul_assoc,add_mul,one_mul]
  refine (pair_norm_le _).trans (add_le_add ?_ ?_)
  · rw [fast_sub,cutForce_fst,cutForce_fst,← P_sub]
    exact hh h.budget.scalar.1
  rw [slow_sub,cutForce_snd,cutForce_snd,← smul_sub,← Q_sub,← P_sub,norm_smul,
    Real.norm_of_nonneg he.1.le]
  exact mul_le_mul he.2 ((norm_Q_le _).trans (hh h.budget.scalar.2)) (norm_nonneg _) h.entry.le

theorem uncut_time (he : e ∈ Ioc 0 p.b)
    (hy : Extended p n e 0 (horizon p e) (Y-meanPath p e)) (hu : u ≤ testEnd p e)
    (hi : ∀ t ∈ Icc 0 u, ‖(Y t).fst‖ ≤ p.d ∧ ‖Q (Y t).snd‖ ≤ p.d)
    (hs : 1 ≤ s) (ht : t ∈ Icc s u) :
    ‖Y t-Y s‖ ≤ passageLip p l b C*(t-s) := by
  have hu' : 0 ≤ u := zero_le_one.trans (hs.trans (ht.1.trans ht.2))
  have h₁ := hu.trans (testEnd_mem h.entry he.1).2.le
  have h₂ : Icc 0 u ⊆ stepInterval p e :=
    (Icc_subset_Icc_right h₁).trans (h.horizon_steps he.1)
  let Z := Y-meanPath p e
  let F := fun r => cutForce p n e r (Z r)+pt 0 (flat (-e))
  have hm (r) (hr : r ∈ Icc 0 u) := hy.full_clock (Icc_subset_Icc_right h₁ hr)
  have hj (r) (hr : r ∈ Icc 0 u) : cutPoint p e r (Z r) = Y r :=
    cutPoint_restore h.cutoff h.scale (hi _ hr).1 (hi _ hr).2 (hm _ hr)
  have hb : BoundedAutonomous p n e 0 u (|forceBound p l b C|+p.b) (actualLip p l b C) Y F := by
    refine ⟨(hy.restrict le_rfl hu' h₁).evolution.restore,fun r hr => ?_,fun r hr v hv => ?_⟩
    · refine (norm_add_le _ _).trans (add_le_add
        ((h.norm he (h₂ hr) n _).trans (le_abs_self _)) ?_)
      rw [pt_slow_norm,norm_flat,abs_neg,abs_of_pos he.1]
      exact he.2
    · have hh := h.actual_bound he (h₂ hr) (h₂ hv) n (Z r) (Z v)
      rw [hj _ hr,hj _ hv] at hh
      unfold F
      rw [add_sub_add_right_eq_sub]
      exact hh
  refine hb.later_lip (R := 2*p.d+p.b) he.1.le h.actual_nonneg (by simpa using hs) ht (fun r hr => ?_)
  have hh : |(Y r).snd 0| ≤ p.b := (congrArg abs (hm r hr)).trans_le
    (clock_on_test h.entry he.1 (Icc_subset_Icc_right hu hr))
  refine (pair_norm_le _).trans ?_
  linarith [(hi _ hr).1,(hi _ hr).2,split_norm (Y r).snd]

end ForceJets

end FoldManifolds
