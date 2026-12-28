module
public import Solution.Reduced.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance of small fluctuations up to twice the entrance time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {w x : X} {v F : ℝ → X} {k M u t : ℝ} {n : ℕ}
namespace HeatPath
variable (h : HeatPath p x M u v F)
include h

theorem retained (hx : P n x = x) (hf : ∀ t ∈ Icc 0 u, P n (F t) = F t)
    (ht : t ∈ Icc 0 u) : P n (v t) = v t := by
  apply P_eq_iff.mpr
  intro j hj
  exact (h.heat j).zero_of_data (by dsimp only; rw [h.start]; exact P_eq_iff.mp hx _ hj)
    (fun s hs => P_eq_iff.mp (hf s hs) _ hj) ht

theorem energy_growth (hf : ∀ t ∈ Icc 0 u, ‖F t‖ ≤ k*‖v t‖)
    (ht : t ∈ Icc 0 u) :
    ‖v t‖ ≤ Real.sqrt (Real.exp ((1+k^2)*u))*‖x‖ := by
  have he : Evolution p pde 0 0 u (fun t => pt (v t) 0) (fun t => pt (F t) 0) := by
    refine ⟨ht.1.trans ht.2,pt_continuousOn h.cont continuousOn_const,
      pt_continuousOn h.load continuousOn_const,fun _ _ => ⟨P_pde _,P_pde _⟩,
      fun j => ⟨h.heat j,fun _ _ => ?_⟩⟩
    simp
  have hb (t) (ht : t ∈ Icc 0 u) : ‖pt (F t) 0‖^2 ≤ k^2 * ‖pt (v t) 0‖^2 := by
    rw [pt_fast_norm,pt_fast_norm,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf _ ht) _
  have hi := he.growth le_rfl (sq_nonneg _) hb ht
  rw [pt_fast_norm,pt_fast_norm,h.start,sub_zero] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Real.exp_pos _).le]
  exact hi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (sq_nonneg _))

end HeatPath

variable {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {δ r : ℝ}

theorem small_slow (hδ : 0 < δ) :
    ∃ r > 0, ∀ n, ∀ w ∈ ballN n r, ∃ M y, Continuous y ∧
      HeatPath p (ext w) M (2*p.b) y (fun t => h.load n (t,y t)) ∧
      ∀ t ∈ Icc 0 (2*p.b), P n (y t) = y t ∧ y t 0 = 0 ∧ ‖y t‖ < δ := by
  obtain ⟨k,_,hh⟩ := h.load_control
  let D := Real.sqrt (Real.exp ((1+k^2)*(2*p.b)))
  have hD : 0 < D := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hb := d.tests.sections.1
  refine ⟨δ/D,div_pos hδ hD,fun n w hw => ?_⟩
  obtain ⟨y,hy,he⟩ := (hh n).1.solve d.length (by positivity) (ext w)
  have hx : P n (ext w) = ext w := by rw [← ext_clip,hw.1]
  refine ⟨_,y,hy,he,fun t ht => ⟨he.retained hx (fun _ _ => P_idem _ _) ht,?_,?_⟩⟩
  · rw [he.mean ht]; simp
  · apply (he.energy_growth (fun t _ => (hh n).2 t _) ht).trans_lt
    rw [norm_ext,mul_comm]; exact (lt_div_iff₀ hD).mp hw.2

end BranchPlan

end FoldManifolds
