module
public import Solution.LinearFlow.Comparison
public import Solution.Selection.Seeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dependence on the retained input and on the Galerkin rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem Subrank.cutForce (h : Subrank n m) (p : Data) (e t : ℝ) (x : E) :
    restrictPair n (FoldManifolds.cutForce p m e t x) = FoldManifolds.cutForce p n e t x := by
  apply pt_ext
  · exact h.project _
  apply eq_of_coords
  intro j
  by_cases hj : keeps n j
  · simp only [restrictPair_apply,pt_snd,cutForce_snd,P_apply,lp.coeFn_smul,Pi.smul_apply,
      Q_apply,ite_eq_left hj,ite_eq_left (h j hj)]
  simp [restrictPair_apply,cutForce_snd,P_apply,Q_apply,hj]

def forceBound (p : Data) (l : ℕ) (b C : ℝ) := (1+p.b)*compositionBound p b C l

namespace CutDomain
variable (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
include h he

theorem norm (ht : t ∈ stepInterval p e) (n : ℕ) (x : E) :
    ‖cutForce p n e t x‖ ≤ forceBound p l b C := by
  have hi {F : Scalar} (hf : ScalarBudget (l+1) b C F) :
      ‖P n (composeX p F e (cutPoint p e t x))‖ ≤ compositionBound p b C l :=
    (norm_P_le _ _).trans (composeX_bound h.order h.length h.alg hf.restrict h.jets (h.mem he ht _))
  rw [forceBound,add_mul,one_mul]
  refine (pair_norm_le _).trans (add_le_add (hi h.budget.scalar.1) ?_)
  rw [cutForce_snd,norm_smul,Real.norm_of_nonneg he.1.le]
  exact mul_le_mul he.2 ((norm_Q_le _).trans (hi h.budget.scalar.2)) (norm_nonneg _) h.entry.le

theorem dependent (hs : s ∈ Icc (-p.h) p.h)
    (hy : Extended p n e (past p e) (last p e) Y)
    (hz : Extended p n e (past p e) (last p e) Z) (ht : t ∈ stepInterval p e) :
    ‖obs p s (Y t-Z t)‖ ≤ Real.exp (forceLip p l b C*(t-past p e)) *
      ‖obs p s (Y (past p e)-Z (past p e))‖ :=
  ((hy.evolution.difference hz.evolution).observed hs.2).gain he.1.le h.lip_nonneg
    (fun _ hr => h.lipschitz he hr hs n _ _) ht

theorem rank (he' : e ≤ 1) (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n) (hnm : Subrank n m)
    (hy : Extended p n e (past p e) (last p e) Y)
    (hz : Extended p m e (past p e) (last p e) Z) (ht : t ∈ stepInterval p e) :
    ‖obs p s (Y t-Z t)‖ ≤ Real.exp (forceLip p l b C*(t-past p e)) *
      (‖obs p s (Y (past p e)-Z (past p e))‖ +
        inverseScale p / e * (n:ℝ)^(s-p.h-2) * forceBound p l b C) := by
  refine hy.evolution.rank_compare hz.evolution h.length ⟨he.1,he'⟩ hs hn h.lip_nonneg
    ((norm_nonneg _).trans (h.norm he ht n 0)) (fun _ hr => h.norm he hr m _) (fun r hr => ?_) ht
  rw [hnm.cutForce]
  exact h.lipschitz he hr hs n _ _

theorem starter_rank (hd : RootDomain p δ) (he' : e ≤ 1) (hs : s ∈ Icc (-p.h) p.h)
    (hn : 0 < n) (hnm : Subrank n m) (hg : EntranceData p n k) (hg' : EntranceData p m k')
    (hf : Starter p n e A k f) (hf' : Starter p m e A k' f') (hw : w ∈ ballN n (2*p.r))
    (hw' : low p e w = w) (ht : t ∈ stepInterval p e) :
    ‖obs p s (f.start w t-f'.start w t)‖ ≤ Real.exp (forceLip p l b C*(t-past p e)) *
      (inverseScale p * (2+forceBound p l b C/e)) * (n:ℝ)^(s-p.h-2) := by
  obtain ⟨hy,hy₀⟩ := hf _ hw hw'
  obtain ⟨hz,hz₀⟩ := hf' _ (hnm.ball hw) hw'
  refine (h.rank he he' hs hn hnm hy hz ht).trans ?_
  rw [hy₀,hz₀]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (hd.seed_rank hg hg' hn hnm hw hs e A)
    _) (Real.exp_pos _).le).trans_eq ?_
  ring

end CutDomain


end FoldManifolds

