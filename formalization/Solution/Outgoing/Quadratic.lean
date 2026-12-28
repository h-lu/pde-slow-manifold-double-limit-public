module
public import Solution.Outgoing.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic growth along the whole outgoing interval at fold contact
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

theorem fold_lt (n : ℕ) (hz : ‖z‖ < h.Z₀) : h.af n z < p.ρ :=
  (le_abs_self _).trans_lt ((h.exit n z hz).trans (by linarith [d.tests.sections.2.1]))

theorem right_inside (hz : ‖z‖ < h.Z₀) (ha : a ∈ Icc (h.af n z) p.ρ) : |a| < d.A := by
  have hi := (h.minimizer n (hz.trans_le h.room.2)).1
  exact abs_lt.mpr ⟨(abs_lt.mp hi).1.trans_le ha.1,ha.2.trans_lt ((le_max_right _ _).trans_lt d.upper)⟩

theorem level_size (n : ℕ) (hz : ‖z‖ < h.Z₀) : |h.level n z| < d.V := by
  have hz' := hz.trans_le h.room.2
  exact (h.root n).size _ (h.inside (h.minimizer n hz').1 hz')

theorem displacement_bounds (n : ℕ) (hz : ‖z‖ < h.Z₀) (ha : |a| < d.A) :
    d.B n (par a z) - h.level n z ∈ Icc (h.c/2*(a-h.af n z)^2) (h.C/2*(a-h.af n z)^2) := by
  have ht : |h.af n z - (h.af n z - a)| < d.A := by rwa [sub_sub_cancel]
  have hf := h.factorization (hz.trans_le h.room.2) ht
  have hq := h.quotient_bounds (hz.trans_le h.room.2) ht
  rw [sub_sub_cancel,sub_sq_comm,mul_comm] at hf
  rw [hf]
  exact ⟨mul_le_mul_of_nonneg_right hq.1 (sq_nonneg _),mul_le_mul_of_nonneg_right hq.2 (sq_nonneg _)⟩

theorem right_speed :
    ∃ c ∈ Ioc 0 h.floor, ∃ C ≥ h.ceiling, ∃ δ ∈ Ioc 0 h.Z₀,
      ∀ n z, ‖z‖ < δ → ∀ a ∈ Icc (h.af n z) p.ρ,
        d.speed n (par a (vOf (h.level n z) z)) ∈
          Icc (c*(a-h.af n z)^2) (C*(a-h.af n z)^2) := by
  obtain ⟨m,hm,M,hM,r,hr,hh⟩ := h.residual
  refine ⟨min h.floor (m*(h.c/2)),⟨lt_min h.floor_pos (mul_pos hm (half_pos h.cpos)),min_le_left _ _⟩,
    max h.ceiling (M*(h.C/2)),le_max_left _ _,min h.Z₀ r,⟨lt_min h.room.1 hr.1,min_le_left _ _⟩,
    fun n z hz a ha => ?_⟩
  obtain ⟨hz₀,hz'⟩ := lt_min_iff.mp hz
  have hu := h.right_inside hz₀ ha
  have hb := h.displacement_bounds n hz₀ hu
  have hv := (h.level_size n hz₀).le
  have hi := hh n a hu z hz' _ hv (sub_nonneg.mp
    ((mul_nonneg (half_pos h.cpos).le (sq_nonneg _)).trans hb.1))
  rw [← d.velocity_eq n hu.le hv (hz₀.trans_le h.zslow)]
  constructor
  · refine le_trans ?_ hi.1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb.1 hm.le)
  · refine hi.2.trans ?_
    apply (mul_le_mul_of_nonneg_left hb.2 hM.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end BranchPlan

end FoldManifolds
