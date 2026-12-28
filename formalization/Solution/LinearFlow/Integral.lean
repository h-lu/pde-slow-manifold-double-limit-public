module
public import Solution.Cut.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duhamel bounds in the full space for differences of trajectories
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s K B R : ℝ} {Y Z F G : Path} {x y : E}

theorem heatPair_integrableOn (p : Data) (e : ℝ) (hf : ContinuousOn F (Icc l u))
    (ht : t ∈ Icc l u) :
    IntervalIntegrable (fun r => heatPair p e (t-r) (F r)) volume l t := by
  have hc : ContinuousOn (fun r => heatPair p e (t-r) (F r)) (Icc l u) :=
    (heatPair_continuous p e).comp_continuousOn
      (f := fun r => (t-r,F r)) ((continuousOn_const.sub continuousOn_id).prodMk hf)
  exact (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

theorem Evolution.full (h : Evolution p n e l u Y F) : Evolution p pde e l u Y F :=
  ⟨h.1,h.2.1,h.2.2.1,fun _ _ => ⟨P_pde _,P_pde _⟩,h.2.2.2.2⟩

theorem Evolution.integral (h : Evolution p n e l u Y F) (he : 0 ≤ e) (ht : t ∈ Icc l u) :
    Y t = duhamel p e l (Y l) F t := by
  have hi := heatPair_integrableOn p e h.2.2.1 ht
  apply pt_ext <;> apply eq_of_coords <;> intro j
  · refine ((h.2.2.2.2 j).1 t ht).trans ?_
    change _ = fastRow j (duhamel p e l (Y l) F t)
    rw [duhamel,map_add,← (fastRow j).intervalIntegral_comp_comm hi]
    congr 1
    · exact (heatPair_fst p e (sub_nonneg.mpr ht.1) _ j).symm
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => (heatPair_fst p e (sub_nonneg.mpr hr.2) _ j).symm
  · refine ((h.2.2.2.2 j).2 t ht).trans ?_
    change _ = slowRow j (duhamel p e l (Y l) F t)
    rw [duhamel,map_add,← (slowRow j).intervalIntegral_comp_comm hi]
    congr 1
    · exact (heatPair_snd p he (sub_nonneg.mpr ht.1) _ j).symm
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => (heatPair_snd p he (sub_nonneg.mpr hr.2) _ j).symm

theorem Evolution.majorized (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc l u)) (hg : ∀ t ∈ Icc l u, ‖F t‖ ≤ g t)
    (ht : t ∈ Icc l u) :
    ‖Y t‖ ≤ ‖Y l‖ + ∫ r in l..t, g r := by
  rw [h.integral he ht,duhamel]
  refine (norm_add_le _ _).trans (add_le_add (heatPair_norm _ _ _ _) ?_)
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r hr =>
    (heatPair_norm _ _ _ _).trans (hg r (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hr))))
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

theorem Evolution.stability (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hf : ∀ t ∈ Icc l u, ‖F t‖ ≤ B + K*‖Y t‖)
    (ht : t ∈ Icc l u) :
    ‖Y t‖ ≤ Real.exp (K*(t-l)) * (‖Y l‖ + (u-l)*B) := by
  refine gronwall_integral hk h.2.1.norm (A := ‖Y l‖ + (u-l)*B) (fun r hr => ?_) ht
  have hc := h.2.1.norm.const_mul K
  have hi := (hc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
    (μ := volume) hr.1
  refine (h.majorized he (continuousOn_const.add hc) hf hr).trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul,← add_assoc]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 l) hb)
    _) _

theorem Evolution.gain (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    (hk : 0 ≤ K) (hf : ∀ t ∈ Icc l u, ‖F t‖ ≤ K*‖Y t‖) (ht : t ∈ Icc l u) :
    ‖Y t‖ ≤ Real.exp (K*(t-l)) * ‖Y l‖ :=
  gronwall_integral hk h.2.1.norm (fun _ hr => h.majorized he (h.2.1.norm.const_mul K) hf hr) ht

theorem evolution_of_duhamel (p : Data) (he : 0 ≤ e) (hl : l ≤ u)
    (hf : Continuous F) (x : E) :
    Evolution p pde e l u (duhamel p e l x F) F :=
  ⟨hl,(duhamel_continuous _ _ _ _ hf).continuousOn,hf.continuousOn,
    fun _ _ => ⟨P_pde _,P_pde _⟩,fun j =>
      ⟨duhamel_fast _ _ _ _ _ hf j,duhamel_slow _ he _ _ _ hf j⟩⟩

end FoldManifolds
