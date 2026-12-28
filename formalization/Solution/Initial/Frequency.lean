module
public import Solution.Initial.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A suitable mode for every small parameter, with uniform amplitude bounds
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

theorem frequency_window (hL : 0 < p.L) (n : ℕ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ j ≥ n, 0 < j ∧ 1 ≤ e*μ p j ∧ e*FoldManifolds.q p j ≤ 5 := by
  filter_upwards [Ioc_mem_nhdsGT one_pos,tiny_mul (μ p (n+1)) one_pos] with e he he'
  have hx : ∃ j, 1 ≤ e*μ p j := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((1:ℝ)/(e*μ p 1))
    have hm := mul_pos he.1 (μ_pos p hL Nat.one_pos)
    refine ⟨k+1,?_⟩
    have hh := (div_lt_iff₀ hm).mp hk
    rw [μ_eq_mul_sq,Nat.cast_add,Nat.cast_one,mul_left_comm]
    exact hh.le.trans (mul_le_mul_of_nonneg_right (by nlinarith) hm.le)
  let j := Nat.find hx
  have hj : 1 ≤ e*μ p j := Nat.find_spec hx
  have hi : n+1 < j := by
    by_contra! h
    linarith only [hj,he',mul_le_mul_of_nonneg_left (μ_mono p h) he.1.le]
  have hh : e*μ p (j-1) < 1 := lt_of_not_ge (Nat.find_min hx (show j-1 < j by omega))
  have hv : μ p j ≤ 4*μ p (j-1) := by
    rw [μ_eq_mul_sq p j,μ_eq_mul_sq p (j-1),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (μ_nonneg _ _)
    have hn : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    nlinarith
  refine ⟨j,by omega,by omega,hj,?_⟩
  unfold FoldManifolds.q
  linarith only [he.2,hh,mul_le_mul_of_nonneg_left hv he.1.le]

theorem weight_sq (p : Data) (j : ℕ) :
    waveWeight p j^2 = (FoldManifolds.q p j)^(-p.h) := by
  rw [waveWeight,← Real.rpow_mul_natCast (q_pos _ _).le]
  push_cast
  ring_nf

theorem crest_comparison (hh : 1/2 < p.h) (he : 0 < e)
    (hj : e*FoldManifolds.q p j ≤ 5) (d : ℝ) :
    (d^2/5^p.h)*e^p.h ≤ crest p j d^2 := by
  rw [crest,mul_pow,weight_sq,Real.rpow_neg (q_pos _ _).le,div_mul_eq_mul_div]
  rw [mul_div_assoc,← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)
  rw [← one_div,div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (q_pos _ _) _),one_mul,
    ← Real.mul_rpow he.le (q_pos _ _).le]
  exact Real.rpow_le_rpow (mul_pos he (q_pos _ _)).le hj (by linarith)

theorem linear_below_power (hh : p.h < 1) (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), A*e ≤ δ*e^p.h := by
  have hi : Tendsto (fun e : ℝ => e^(1-p.h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt,id_eq,Real.zero_rpow (sub_pos.mpr hh).ne'] using
      (continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hh).le) :
        ContinuousAt (fun x : ℝ => x^(1-p.h)) 0).continuousWithinAt (s := Ioi 0)
  filter_upwards [self_mem_nhdsWithin,(hi.const_mul A).eventually
    (eventually_le_nhds (by simpa using hδ))] with e he hh
  have hp : 0 < e := he
  have h := mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos hp p.h).le
  rwa [mul_assoc,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at h

theorem cooling_time (hc : 1 ≤ c) (hσ : σ ∈ Icc (1/2) 1) :
    ∃ t ∈ Icc 0 1, Real.exp (-c*t) = σ := by
  apply intermediate_value_Icc' (f := fun t => Real.exp (-c*t)) zero_le_one (by fun_prop)
  rw [mul_zero,Real.exp_zero,mul_one,Real.exp_neg,inv_eq_one_div]
  exact ⟨(div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ) < 2)
    ((show 2 ≤ c+1 by linarith).trans (Real.add_one_le_exp c))).trans hσ.1,hσ.2⟩

end FoldManifolds
