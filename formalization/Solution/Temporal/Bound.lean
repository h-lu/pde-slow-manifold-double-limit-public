module
public import Solution.Temporal.Rescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform time Lipschitz estimates away from the initial time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M D₀ D₁ τ u t s v r a δ R B L H : ℝ}
  {Y Z F G : Path} {x y : E}

def timeChange (τ δ : ℝ) (Y : Path) (t : ℝ) :=
  ‖Y (unitClock τ (1+δ) t) - Y (unitClock τ 1 t)‖

namespace BoundedAutonomous
variable (h : BoundedAutonomous p n e τ u B K Y F)
include h

theorem time_change (hδ : 0 ≤ δ) (hu : τ+(1+δ) ≤ u) :
    ContinuousOn (timeChange τ δ Y) (Icc 0 1) := by
  have hc (a : ℝ) (ha : 0 ≤ a) (hu' : τ+a ≤ u) :=
    h.flow.2.1.comp (unitClock_cont τ a).continuousOn (s := Icc 0 1)
      (fun _ hr => unitClock_mem ha hu' hr)
  exact ((hc _ (by positivity) hu).sub (hc 1 zero_le_one (by linarith))).norm

theorem time_majorant (he : 0 ≤ e) (hδ : 0 ≤ δ) (hu : τ+(1+δ) ≤ u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    timeChange τ δ Y t ≤ δ*(‖Y τ‖+2*B) + ∫ r in (0:ℝ)..t, K*timeChange τ δ Y r := by
  have hu' : τ+1 ≤ u := by linarith
  have ha : 0 < 1+δ := by positivity
  have hf := h.flow.2.2.1
  have hc := (h.time_change hδ hu).const_mul K
  have hi := (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have h₁ : ‖∫ r in (0:ℝ)..t,
      scaledHeat p e τ (1+δ) t F r-scaledHeat p e τ 1 t F r‖ ≤
      ∫ r in (0:ℝ)..t, (2*δ*B + K*timeChange τ δ Y r) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun r hr => ?_) (intervalIntegrable_const.add hi)
    have hr' := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hr)
    have hg := unitClock_mem ha.le hu hr'
    have hg' := unitClock_mem zero_le_one hu' hr'
    simp only [scaledHeat,one_smul,one_mul]
    exact (relative_heat_source p e (sub_nonneg.mpr hr.2) hδ
      (h.bounded _ hg) _).trans (add_le_add le_rfl (h.lip _ hg _ hg'))
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₁
  rw [timeChange,h.flow.rescaled he ha hu ht,h.flow.unscaled he hu' ht,add_sub_add_comm,
    ← intervalIntegral.integral_sub (scaledHeat_integrable p e ha.le hu hf ht)
      (scaledHeat_integrable p e zero_le_one hu' hf ht)]
  have hB := (norm_nonneg _).trans (h.bounded τ (left_mem_Icc.mpr h.flow.1))
  refine (norm_add_le _ _).trans ((add_le_add (relative_heat p e ht.1 hδ _) h₁).trans ?_)
  have hh := mul_le_of_le_one_left (show 0 ≤ 2*δ*B by positivity) ht.2
  linarith only [hh]

theorem time_lip (he : 0 ≤ e) (hk : 0 ≤ K) (hδ : 0 ≤ δ) (hu : τ+(1+δ) ≤ u) :
    ‖Y (τ+(1+δ))-Y (τ+1)‖ ≤ Real.exp K*(‖Y τ‖+2*B)*δ := by
  have hi := gronwall_integral hk (h.time_change hδ hu) (fun _ ht => h.time_majorant he hδ hu ht)
    (right_mem_Icc.mpr zero_le_one)
  rw [timeChange,unitClock,unitClock,mul_one,mul_one,add_comm _ τ,add_comm (1:ℝ) τ,
    sub_zero,mul_one] at hi
  exact hi.trans_eq (by ring)

theorem later_lip (he : 0 ≤ e) (hk : 0 ≤ K) (hs : τ+1 ≤ s) (ht : t ∈ Icc s u)
    (hy : ∀ r ∈ Icc τ u, ‖Y r‖ ≤ R) : ‖Y t-Y s‖ ≤ Real.exp K*(R+2*B)*(t-s) := by
  have h₁ : τ ≤ s-1 := by linarith
  have h₂ : s-1 ≤ u := by linarith [ht.1,ht.2]
  have h' : BoundedAutonomous p n e (s-1) u B K Y F :=
    ⟨h.flow.restrict h₁ h₂ le_rfl,fun _ hr => h.bounded _ (Icc_subset_Icc_left h₁ hr),
      fun _ hr _ hv => h.lip _ (Icc_subset_Icc_left h₁ hr) _ (Icc_subset_Icc_left h₁ hv)⟩
  have hδ := sub_nonneg.mpr ht.1
  have hi := h'.time_lip he hk hδ (by linarith [ht.2])
  rw [show s-1+(1+(t-s)) = t by ring,sub_add_cancel] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (hy _ ⟨h₁,h₂⟩) le_rfl) (Real.exp_pos _).le) hδ)

end BoundedAutonomous

end FoldManifolds
