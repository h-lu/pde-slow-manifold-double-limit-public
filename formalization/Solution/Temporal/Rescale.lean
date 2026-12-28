module
public import Solution.Temporal.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duhamel formulas on the same parameter interval for two time scales
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M D₀ D₁ τ u t s v r a δ R B L H : ℝ}
  {Y Z F G : Path} {x y : E}

def unitClock (τ a : ℝ) (r : ℝ) := a*r+τ

theorem unitClock_mem (ha : 0 ≤ a) (hs : τ+a ≤ u) (hr : r ∈ Icc (0:ℝ) 1) :
    unitClock τ a r ∈ Icc τ u :=
  ⟨le_add_of_nonneg_left (mul_nonneg ha hr.1),
    (add_le_add_left (mul_le_of_le_one_right ha hr.2) _).trans ((add_comm _ _).trans_le hs)⟩

theorem unitClock_cont (τ a : ℝ) : Continuous (unitClock τ a) := by unfold unitClock; fun_prop

def scaledHeat (p : Data) (e τ a t : ℝ) (F : Path) (r : ℝ) :=
  a • heatPair p e (a*(t-r)) (F (unitClock τ a r))

theorem scaledHeat_integrable (p : Data) (e : ℝ) (ha : 0 ≤ a) (hu : τ+a ≤ u)
    (hf : ContinuousOn F (Icc τ u)) (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (scaledHeat p e τ a t F) volume 0 t := by
  have hc : ContinuousOn (scaledHeat p e τ a t F) (Icc (0:ℝ) 1) :=
    (continuousOn_const (c := a)).smul ((heatPair_continuous p e).comp_continuousOn
      (f := fun r => (a*(t-r),F (unitClock τ a r))) ((by fun_prop : ContinuousOn
        (fun r : ℝ => a*(t-r)) (Icc 0 1)).prodMk
          (hf.comp (unitClock_cont τ a).continuousOn fun _ hr => unitClock_mem ha hu hr)))
  exact (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

theorem Evolution.rescaled (h : Evolution p n e τ u Y F) (he : 0 ≤ e)
    (ha : 0 < a) (hu : τ+a ≤ u) (ht : t ∈ Icc (0:ℝ) 1) :
    Y (unitClock τ a t) = heatPair p e (a*t) (Y τ) +
      ∫ r in (0:ℝ)..t, scaledHeat p e τ a t F r := by
  rw [h.integral he (unitClock_mem ha.le hu ht),duhamel,
    show unitClock τ a t - τ = a*t from add_sub_cancel_right _ _]
  congr 1
  let g : Path := fun r => heatPair p e (unitClock τ a t-r) (F r)
  have hh : scaledHeat p e τ a t F = fun r => a • g (a*r+τ) := by
    funext r
    simp only [scaledHeat,g,unitClock,add_sub_add_right_eq_sub,mul_sub]
  rw [hh,intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_add g ha.ne',
    smul_inv_smul₀ ha.ne',mul_zero,zero_add]
  rfl

theorem Evolution.unscaled (h : Evolution p n e τ u Y F) (he : 0 ≤ e)
    (hu : τ+1 ≤ u) (ht : t ∈ Icc (0:ℝ) 1) :
    Y (unitClock τ 1 t) = heatPair p e t (Y τ) +
      ∫ r in (0:ℝ)..t, scaledHeat p e τ 1 t F r := by
  simpa only [one_mul] using h.rescaled he zero_lt_one hu ht

structure BoundedAutonomous (p : Data) (n : ℕ) (e τ u B K : ℝ) (Y F : Path) : Prop where
  flow : Evolution p n e τ u Y F
  bounded : ∀ t ∈ Icc τ u, ‖F t‖ ≤ B
  lip : ∀ t ∈ Icc τ u, ∀ s ∈ Icc τ u, ‖F t-F s‖ ≤ K*‖Y t-Y s‖

end FoldManifolds
