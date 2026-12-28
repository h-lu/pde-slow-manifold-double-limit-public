module
public import Solution.LeastGain.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An upper bound for a solution with only high rows at the terminal time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {r₀ l₀ H₀ H₁ a₀ b₀ : ℝ} {i I J' : ℕ}

theorem sqSpeed_upper (k x f : ℝ) : sqSpeed k x f + 2*(k*x^2) ≤ x^2 + f^2 := by
  unfold sqSpeed
  linarith only [sq_nonneg (x-f)]

theorem massSpeed_upper (p : Data) (e : ℝ) (m : ℕ) (v w : E) :
    (∑ j ∈ Finset.range m, energySpeed j p e v w) +
      2*moment p e m v ≤ ‖v‖^2+‖w‖^2 := by
  refine le_trans ?_ (add_le_add (mass_le m v) (mass_le m w))
  unfold mass moment
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold rowMoment rowEnergy energySpeed
  linear_combination sqSpeed_upper (μ p j) (v.fst j) (w.fst j) +
    sqSpeed_upper (e*μ p j) (v.snd j) (w.snd j)

theorem Evolution.terminal_decay (hy : Evolution p n e τ t Y F)
    (hn : 0 < n) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hf : ∀ s ∈ Icc τ t, ‖F s‖^2 ≤ K*‖Y s‖^2)
    (hh : a+1+K+K*(t-τ) < H₀) (hu : H₀*‖Y t‖^2 ≤ moment p e n (Y t)) :
    ‖Y t‖ ≤ Real.exp (-(a*(t-τ)))*‖Y τ‖ := by
  rcases (norm_nonneg (Y t)).eq_or_lt with hh'|hp
  · rw [← hh']; positivity
  let d := 2*a
  have hd : Continuous (fun s => Real.exp (d*s)) := (continuous_const.mul continuous_id').rexp
  have hm := (mass_continuous n).comp_continuousOn hy.2.1
  have hi (s) (hs : s ∈ Ioo τ t) :
      d*mass n (Y s) + (∑ j ∈ Finset.range n, energySpeed j p e (Y s) (F s)) ≤ 0 := by
    have hs' := Ioo_subset_Icc_self hs
    rw [(hy.2.2.2.1 _ hs').mass_eq hn le_rfl]
    unfold d
    linear_combination 2*hy.earlier_moment hn he hK hf hh hu hp hs' +
      massSpeed_upper p e n (Y s) (F s) + hf s hs' + (1+K)*sq_nonneg ‖Y s‖
  have h₀ := le_of_nonpos_deriv (x := fun s => Real.exp (d*s)*mass n (Y s))
    (hd.continuousOn.mul hm) (fun s hs => by
      refine ⟨_,?_,(exp_rate_deriv d s).mul (hy.mass_deriv hs n)⟩
      linear_combination Real.exp (d*s) * hi s hs) (right_mem_Icc.mpr hy.1)
  rw [(hy.2.2.2.1 _ (right_mem_Icc.mpr hy.1)).mass_eq hn le_rfl,
    (hy.2.2.2.1 _ (left_mem_Icc.mpr hy.1)).mass_eq hn le_rfl] at h₀
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  have hc := mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (-(d*t))).le
  rwa [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul,show -(d*t)+d*τ = 2*(-(a*(t-τ))) by unfold d; ring] at hc

end FoldManifolds

