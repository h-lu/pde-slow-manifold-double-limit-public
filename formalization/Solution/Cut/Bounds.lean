module
public import Solution.Cut.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separate projected bounds for the fast and slow equations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}
variable {a₁ a₂ : ℝ}

def RowBounds (p : Data) (e i D : ℝ) (x : E) :=
  ‖lower p i x.fst‖ ≤ D ∧ ‖lower p i x.snd‖ ≤ e*D

theorem RowBounds.total {D : ℝ} (h : RowBounds p e i D x) (he : e ≤ 1) :
    ‖obs p i x‖ ≤ 2*D := by
  rw [two_mul]
  exact (pair_norm_le _).trans (add_le_add h.1
    (h.2.trans (mul_le_of_le_one_left ((norm_nonneg _).trans h.1) he)))

theorem RowBounds.project {D : ℝ} {f g : X} (he : 0 ≤ e) (hi : i ≤ p.h)
    (hf : ‖lower p i f‖ ≤ D) (hg : ‖lower p i g‖ ≤ D) (n : ℕ) :
    RowBounds p e i D (pt (P n f) (e • Q (P n g))) := by
  unfold RowBounds
  rw [pt_fst,pt_snd,lower_smul hi,lower_Q hi,lower_P p hi,lower_P p hi,norm_smul,
    Real.norm_of_nonneg he]
  exact ⟨(norm_P_le _ _).trans hf,mul_le_mul_of_nonneg_left
    ((norm_Q_le _).trans ((norm_P_le _ _).trans hg)) he⟩


namespace ForceJets
variable (h : ForceJets p l K b C M) (hf : ScalarBudget (l+2) b C F)
  (he : e ∈ Ioc 0 p.b) (ht : t ∈ stepInterval p e)

include h he ht

theorem field (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (x v : E) :
    RowBounds p e i (cutLip p l b C * ‖obs p i v‖) (rhsJac p n e t x (0,v)) := by
  rw [h.rhs_apply he ht]
  exact .project he.1.le hi.2 (h.jac_field h.extra.scalar.1 he ht hi x v)
    (h.jac_field h.extra.scalar.2 he ht hi x v) n

theorem lipschitz_field (n : ℕ) (x v : E) :
    ‖rhsJac p n e t x (0,v)‖ ≤ forceLip p l b C * ‖v‖ := by
  have hi := h.field he ht (i := p.h) ⟨by linarith [h.order],le_rfl⟩ n x v
  unfold RowBounds at hi
  rw [lower_self,lower_self,obs_self] at hi
  rw [forceLip,mul_assoc,add_mul,one_mul]
  exact (pair_norm_le _).trans (add_le_add hi.1 (hi.2.trans
    (mul_le_mul_of_nonneg_right he.2 (mul_nonneg (cutLip_nonneg _ _ _ _) (norm_nonneg _)))))

variable (he' : e ≤ 1)
include he'

theorem full (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (x : E) (z : ℝ × E) :
    RowBounds p e i (fullLip p l b C * orderSize p i z) (rhsJac p n e t x z) := by
  rw [h.rhs_apply he ht]
  exact .project he.1.le hi.2 (h.jac_bound h.extra.scalar.1 he ht he' hi x z)
    (h.jac_bound h.extra.scalar.2 he ht he' hi x z) n

theorem change (hi : WeakOrders p i a₁ a₂) (n : ℕ) (x y : E) (z : ℝ × E) :
    RowBounds p e i (jacLip p l b C M * ‖obs p a₁ (x-y)‖ * orderSize p a₂ z)
      (rhsJac p n e t x z - rhsJac p n e t y z) := by
  rw [h.rhs_apply he ht,h.rhs_apply he ht,pt_sub,← smul_sub,← Q_sub,← P_sub,← P_sub]
  exact .project he.1.le hi.output.2 (h.jac_change h.extra.scalar.1 he ht he' hi x y z)
    (h.jac_change h.extra.scalar.2 he ht he' hi x y z) n

theorem shift (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (x y : E) (z : ℝ × E) :
    RowBounds p e i (jacLip p l b C M * ‖x-y‖ * orderSize p i z)
      (rhsJac p n e t x z - rhsJac p n e t y z) := by
  simpa only [obs_self] using h.change he ht he' (a₁ := p.h) (a₂ := i)
    ⟨hi,Or.inr ⟨rfl,rfl⟩⟩ n x y z

theorem shifted_remote (hi : i ∈ Icc (-p.h) p.h) (hk : 2*k ≤ j) (hv : HighPair j (x-y))
    (z : ℝ × E) (n : ℕ) :
    |lower p i (rhsJac p n e t x z - rhsJac p n e t y z).fst k| ≤
      remoteScale p k * shiftRemote p l b C M * ‖x-y‖ * orderSize p i z := by
  rw [h.rhs_apply he ht,h.rhs_apply he ht,pt_sub,pt_fst,← P_sub,lower_P p hi.2,P_apply]
  have ha := h.distant h.extra.scalar.1 he ht he' hi hk hv z
  split
  · exact ha
  rw [abs_zero]; exact (abs_nonneg _).trans ha

end ForceJets

end FoldManifolds

