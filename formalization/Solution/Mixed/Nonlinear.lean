module
public import Solution.Mixed.Observed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact weighted source for two arbitrary trial paths
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {j n l : ℕ} {e τ t i K b C L R : ℝ} {x y : E}

theorem cutLip_le_forceLip (h : CutDomain p l K b C) : cutLip p l b C ≤ forceLip p l b C :=
  le_mul_of_one_le_left (cutLip_nonneg _ _ _ _) (le_add_of_nonneg_right h.entry.le)

theorem StepSource.scale (h : StepSource p e j L R x y) (a : ℝ) :
    StepSource p e j L R (a • x) (a • y) := by
  have hu : selectedSlow j (a • x) = a • selectedSlow j x := by
    apply pt_ext
    · exact (smul_zero a).symm
    · change (a • x.snd) j • axis j = a • x.snd j • axis j
      rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_smul]
  refine ⟨?_,?_,fun k hk => ?_⟩
  · rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.1 (norm_nonneg a)
  · change ‖a • y.snd‖ ≤ _
    rw [norm_smul,norm_smul,mul_left_comm L,mul_left_comm e]
    exact mul_le_mul_of_nonneg_left h.2.1 (norm_nonneg a)
  · change |(a • y.fst) k| ≤ _
    rw [hu,← smul_sub,norm_smul,norm_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      abs_mul,Real.norm_eq_abs,mul_left_comm L,mul_left_comm (R*_ ),← mul_add]
    exact mul_le_mul_of_nonneg_left (h.2.2 k hk) (abs_nonneg _)

theorem CutDomain.step_source (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1/16) (hj : 0 < j) (ht : t ∈ stepInterval p e)
    (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (x y : E) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (obs p i (x-y)) (obs p i (cutForce p n e t x - cutForce p n e t y)) := by
  have hc := cutLip_le_forceLip h
  refine ⟨h.lipschitz he ht hi n x y, (h.estimate he ht hi n x y).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) he.1.le),?_⟩
  intro k hk
  let z := y + selectedSlow j (x-y)
  have hz : z-y = selectedSlow j (x-y) := add_sub_cancel_left _ _
  have hz' : x-z = x-y-selectedSlow j (x-y) := (sub_sub _ _ _).symm
  have hp : HighPair j (z-y) := hz.symm ▸ high_selected j (x-y)
  have hd := h.remote he ht hi (hk.remote h.length ⟨he.1,he'⟩ hj) hp n
  rw [hz,obs_selected_comm hi.2] at hd
  have h₁ := h.estimate he ht hi n x z
  rw [hz',obs_sub p hi.2,obs_selected_comm hi.2] at h₁
  have hu := (coord_le _ k).trans (h₁.1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  have hv := hd.trans (mul_le_mul_of_nonneg_right (hk.decay h.order h.length he.1 hj l b C) (norm_nonneg _))
  change |lower p i _ k| ≤ _
  rw [← sub_add_sub_cancel (cutForce p n e t x) (cutForce p n e t z) (cutForce p n e t y),
    WithLp.add_fst,lower_add p hi.2,lp.coeFn_add,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

def tilt (p : Data) (e τ : ℝ) (j : ℕ) (t : ℝ) := Real.exp (slowRate p e j*(t-τ))

def incForce (p : Data) (n : ℕ) (e τ : ℝ) (j : ℕ) (t : ℝ) (z x : E) : E :=
  tilt p e τ j t •
    (cutForce p n e t (z + (tilt p e τ j t)⁻¹ • x) - cutForce p n e t z)

theorem tilt_pos (p : Data) (e τ : ℝ) (j : ℕ) (t : ℝ) : 0 < tilt p e τ j t :=
  Real.exp_pos _

@[simp] theorem tilt_self (p : Data) (e τ : ℝ) (j : ℕ) : tilt p e τ j τ = 1 := by simp [tilt]

theorem CutDomain.inc_source (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (he' : e ≤ 1/16) (hj : 0 < j) (ht : t ∈ stepInterval p e)
    (hi : i ∈ Icc (-p.h) p.h) (n : ℕ) (τ : ℝ) (z x y : E) :
    StepSource p e j (forceLip p l b C) (remoteBase p l b C e)
      (obs p i (x-y)) (obs p i (incForce p n e τ j t z x - incForce p n e τ j t z y)) := by
  let a := tilt p e τ j t
  have ha : a ≠ 0 := (tilt_pos _ _ _ _ _).ne'
  have H := (h.step_source he he' hj ht hi n (z + a⁻¹ • x) (z + a⁻¹ • y)).scale a
  rw [add_sub_add_left_eq_sub,← smul_sub,← obs_smul hi.2,smul_inv_smul₀ ha,
    ← obs_smul hi.2] at H
  rw [incForce,incForce,← smul_sub,sub_sub_sub_cancel_right]
  exact H


end FoldManifolds

