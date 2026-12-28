module
public import Solution.Regularity.Fast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformly small slow fluctuation speed at every sufficiently late age
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

def speedCeil (p : Data) (l : ℕ) (b C a : ℝ) :=
  ageCost p l b C a/a + 2*smoothCost p C (ageCost p l b C a) (l+1)

def speedRows (p : Data) (l : ℕ) (b C a r : ℝ) :=
  capRows p (speedCeil p l b C a) (waveScale p l b C*r/a + 2*(waveScale p l b C*r))

def speedBound (p : Data) (l : ℕ) (b C a r : ℝ) := ‖speedRows p l b C a r‖

def waveVelocity (p : Data) (n : ℕ) (e η : ℝ) (Y : Path) :=
  diffField (fun j => η*μ p j) (wavePath Y) (feedPath p n e η Y)

theorem ForceJets.speed_limit (h : ForceJets p l K b C M) (ha : 0 < a) :
    Tendsto (speedBound p l b C a) (𝓝 0) (𝓝 0) := by
  have h₀ : 0 ≤ speedCeil p l b C a :=
    add_nonneg (div_pos (h.age_pos ha) ha).le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hh : Tendsto (fun r => waveScale p l b C*r/a + 2*(waveScale p l b C*r)) (𝓝 0) (𝓝 0) :=
    by simpa using (show Continuous (fun r => waveScale p l b C*r/a + 2*(waveScale p l b C*r))
      by fun_prop).tendsto 0
  simpa only [norm_zero] using! ((capRows_zero h.length h₀).comp hh).norm

namespace AgedDriver
variable (q : AgedDriver p n l K b C e η u r a Y) (h : ForceJets p l K b C M)
include q h

theorem row (ht : t ∈ Icc 0 u) (hs : a ≤ η*t) (j : ℕ) :
    |feedPath p n e η Y t j| ≤ η*(smoothCost p C (ageCost p l b C a) (l+1)*firstWeights p j) := by
  rw [feedPath,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos q.rate]
  exact mul_le_mul_of_nonneg_left (h.wave_row (by simp) (q.region _ ht) (q.fast t ht hs)
    (q.smooth h q.age ht hs) _ _) q.rate.le

theorem smooth_wave (ht : t ∈ Icc 0 u) (hs : a ≤ η*t) :
    RowSmooth p (ageCost p l b C a) (wavePath Y t) := by
  intro j
  rw [wavePath,Q_apply]
  split
  · rw [abs_zero,mul_zero]; exact (h.age_pos q.age).le
  exact q.smooth h q.age ht hs j

theorem velocity_rows (ht : t ∈ Icc (2*a/η) u) (j : ℕ) :
    |-(η*μ p j)*wavePath Y t j+feedPath p n e η Y t j| ≤ (η • speedRows p l b C a r) j := by
  let z := a/η
  have hz : 0 < z := div_pos q.age q.rate
  have hz' : z ≤ 2*a/η := div_le_div_of_nonneg_right (by linarith [q.age]) q.rate.le
  have h₁ : z ≤ t := hz'.trans ht.1
  have h₂ : a ≤ η*z := by rw [show η*z = a from mul_div_cancel₀ _ q.rate.ne']
  have h₃ : a ≤ η*(t-z) := by
    rw [mul_sub,show η*z = a from mul_div_cancel₀ _ q.rate.ne']
    linarith only [(div_le_iff₀ q.rate).mp ht.1]
  have hi : z ∈ Icc 0 u := ⟨hz.le,h₁.trans ht.2⟩
  have hr := (norm_nonneg _).trans (q.value hi)
  have hw := waveScale_pos p l b C
  have hI : Icc z t ⊆ Icc 0 u := Icc_subset_Icc hz.le ht.2
  refine (q.heat.restrict hz.le hi.2 le_rfl).cap h.length q.age q.rate ⟨h₁,ht.2⟩ h₃
    (h.age_pos q.age).le (D₁ := smoothCost p C (ageCost p l b C a) (l+1)) (Real.sqrt_nonneg _)
    (q.smooth_wave h hi h₂) (fun s hs => q.row h (hI hs)
      (h₂.trans (mul_le_mul_of_nonneg_left hs.1 q.rate.le))) (R := waveScale p l b C*r)
    (mul_nonneg hw.le hr) ?_ ?_ j
  · exact (q.value hi).trans (le_mul_of_one_le_left hr
      (le_add_of_nonneg_right (compositionLip_nonneg _ _ _ _)))
  · intro s hs
    exact (q.force h (hI hs)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr) q.rate.le)

theorem velocity (hu : 2*a/η ≤ u) :
    RowDerivative (wavePath Y) (waveVelocity p n e η Y) (2*a/η) u (η • speedRows p l b C a r) ∧
    ContinuousOn (waveVelocity p n e η Y) (Icc (2*a/η) u) :=
  (q.heat.restrict (div_nonneg (by linarith [q.age]) q.rate.le) hu le_rfl).derivative
    (fun _ ht => q.velocity_rows h ht)

theorem speed (ht : t ∈ Ioo (2*a/η) u) :
    HasDerivAt (wavePath Y) (waveVelocity p n e η Y t) t ∧
    ‖waveVelocity p n e η Y t‖ ≤ η*speedBound p l b C a r := by
  have hh := (q.velocity h (ht.1.trans ht.2).le).1
  refine ⟨hh.derivative ht,(norm_le_of_coords (y := η • speedRows p l b C a r)
    (fun j => (hh.bound _ ht j).trans (le_abs_self _))).trans_eq ?_⟩
  rw [norm_smul,Real.norm_of_nonneg q.rate.le]; rfl

theorem lip (hs : s ∈ Icc (2*a/η) u) (ht : t ∈ Icc s u) :
    ‖wavePath Y t-wavePath Y s‖ ≤ η*(t-s)*speedBound p l b C a r := by
  have hh := (q.velocity h (hs.1.trans hs.2)).1
  refine (hh.lip hs ⟨hs.1.trans ht.1,ht.2⟩ ht.1).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg q.rate.le,speedBound]; ring

end AgedDriver

end FoldManifolds

