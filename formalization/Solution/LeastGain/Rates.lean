module
public import Solution.LeastGain.Finite
public import Solution.Threshold.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two smaller terminal cutoffs with combined dimension below the starting rank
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

theorem terminal_rows (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (ha : a ∈ Ioo 0 (1/6)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ i j : ℕ, 1+i+j < J p e ∧
      (1-4*a)*e*FoldManifolds.M p e ≤ μ p i ∧
      (1-4*a)*e*FoldManifolds.M p e ≤ e*μ p j := by
  have h₀ := ha.1
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < a^2),
    (J_real_limit (zero_lt_one.trans_le hB)).eventually (eventually_gt_atTop (3/a))]
    with e he hj
  let x := (J p e:ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr (J_pos p e)
  have ht : 3 < a*x := (div_lt_iff₀' h₀).mp hj
  have hm : FoldManifolds.M p e ≤ x^2 := by
    rw [M_pi hπ]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx) (sub_le_self _ zero_le_one) 2
  let i := ⌈a*x⌉₊
  let j := ⌈(1-2*a)*x⌉₊
  have h₁ : 0 ≤ 1-4*a := by linarith [ha.2]
  have h₂ : 0 ≤ (1-2*a)*x := mul_nonneg (by linarith [ha.2]) (by linarith)
  refine ⟨i,j,?_,?_,?_⟩
  · have hi : (i:ℝ) < a*x+1 := Nat.ceil_lt_add_one (by linarith)
    have hj' : (j:ℝ) < (1-2*a)*x+1 := Nat.ceil_lt_add_one h₂
    exact_mod_cast (show 1+(i:ℝ)+(j:ℝ) < (J p e:ℝ) from by change _ < x; linarith)
  · rw [μ_pi _ hπ]
    have hi := pow_le_pow_left₀ (by linarith : 0 ≤ a*x) (Nat.le_ceil (a*x)) 2
    have hd : (1-4*a)*e ≤ a^2 :=
      (mul_le_of_le_one_left he.1.le (by linarith)).trans he.2
    refine (mul_le_mul hd hm (μ_nonneg p _) (sq_nonneg a)).trans ?_
    rw [← mul_pow]
    exact hi
  rw [μ_pi _ hπ,mul_comm (1-4*a),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he.1.le
  have hd : 1-4*a ≤ (1-2*a)^2 := by nlinarith [sq_nonneg a]
  refine (mul_le_mul hd hm (μ_nonneg p _) (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ h₂ (Nat.le_ceil _) 2


theorem terminal_margin (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hh : 1/2 < p.h) (ha : 0 < a) (L : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ stepInterval p e,
      (1-5*a)*e*FoldManifolds.M p e + 1 + L^2 + L^2*(t-past p e) <
        (1-4*a)*e*FoldManifolds.M p e := by
  let D := 1+L^2+L^2*(3*p.b+1)
  have hi := (J_div_M hπ (zero_lt_one.trans_le hB)).const_mul D
  rw [mul_zero] at hi
  filter_upwards [Ioc_mem_nhdsGT one_pos,absorb_inverse_power 1 2 hB,
    hi.eventually (gt_mem_nhds ha),
    (M_tendsto hπ (zero_lt_one.trans_le hB)).eventually (eventually_gt_atTop 0)]
    with e he h₀ h₁ h₂ t ht
  have he' : 0 < e := he.1
  have h₃ := h₀.trans (J_lower p e)
  rw [one_mul,Real.rpow_neg he'.le,Real.rpow_two,inv_le_iff_one_le_mul₀ (by positivity)] at h₃
  rw [← mul_div_assoc,div_lt_iff₀ h₂] at h₁
  have hu : e*(t-past p e) ≤ 3*p.b+1 := by
    have hv := (le_div_iff₀ he').mp ht.2
    linarith only [hv,he.2,mul_le_mul_of_nonneg_left (past_bounds p hh e).1 he'.le]
  have hg : e*(1+L^2+L^2*(t-past p e)) ≤ D := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right he.2
      (show 0 ≤ 1+L^2 by positivity),mul_le_mul_of_nonneg_left hu (sq_nonneg L)]
  have hd := (mul_pos he' (show 0 < 1+L^2+L^2*(t-past p e)
    from add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.1)))).trans_le hg
  apply lt_of_mul_lt_mul_left _ he'.le
  linarith only [hg,mul_le_mul_of_nonneg_left h₃ hd.le,mul_lt_mul_of_pos_right h₁
    (show 0 < e^2 by positivity)]


end FoldManifolds
