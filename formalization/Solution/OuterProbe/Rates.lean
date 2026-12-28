module
public import Solution.OuterProbe.Cut
public import Solution.RankMargin.Price
public import Solution.Damped.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform absorption of fixed growth rates by the flat feedback
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

def leakSize (p : Data) (e a : ℝ) := 2*(feedbackLip p a * stepLength p e)

theorem SlowBox.leak_nn (h : SlowBox p e a) : 0 ≤ leakSize p e a :=
  mul_nonneg (by norm_num) (mul_nonneg h.lip h.length.le)

theorem SlowBox.leak_up (h : SlowBox p e a) (hu : u ≤ last p e) :
    2*(feedbackLip p a*(u-past p e)) ≤ leakSize p e a :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) h.lip)
    (by norm_num)

theorem step_growth (hh : 1/2 < p.h) (he : e ∈ Ioc 0 1) :
    stepLength p e ≤ (3*p.b+1)/e := by
  rw [stepLength,last,add_div,sub_eq_add_neg]
  exact add_le_add_right ((neg_le.mpr (past_bounds p hh e).1).trans ((one_le_div he.1).mpr he.2)) _

theorem Moderate.steps (hh : 1/2 < p.h) (hB : 1 ≤ p.B) (hb : 0 ≤ β) :
    Moderate p (fun e => bandFactor p e β) := by
  apply Subexp.mono (Moderate.exp hB (β*(3*p.b+1)))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
  rw [abs_of_pos (bandFactor_pos _ _ _),bandFactor,Real.exp_le_exp,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (step_growth hh he) hb

theorem Moderate.leaks (g : ForceJets p d₀ K b C M)
    (h : Moderate p φ) (hB : 1 ≤ p.B) (hD : D ∈ Ioc 0 (Real.exp (-1))) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), leakSize p e (drive p D e) * |φ e| ≤ η := by
  have hi : Moderate p (fun e => 2*productScale p*(2*slowWidth p)*stepLength p e*φ e) :=
    ((Moderate.const hB _).mul (show Moderate p (stepLength p) from
      (entry_frequency hB).length g)).mul h
  filter_upwards [hi.drive_small hB hD hη,self_mem_nhdsWithin] with e he h₀
  have hp := drive_pos hB hD.1 h₀
  unfold leakSize feedbackLip
  refine le_trans ?_ he
  rw [abs_mul]
  exact le_trans (le_of_eq (show _ = drive p D e *
      (2*productScale p*(2*slowWidth p)*stepLength p e*|φ e|) by ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) hp.le)

theorem bandFactor_bound (hb : 0 ≤ β) (ht : t ≤ last p e) :
    Real.exp (β*(t-past p e)) ≤ bandFactor p e β :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) hb)

end FoldManifolds

