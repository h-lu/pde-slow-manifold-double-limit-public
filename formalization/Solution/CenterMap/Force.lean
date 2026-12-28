module
public import Solution.CenterMap.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for the slow load at the actual end of a centered orbit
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
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

def fieldLeak (p : Data) (a : ℝ) := a * productScale p * slowWidth p * slowWidth p

theorem SlowBox.field_nn (g : SlowBox p e a) : 0 ≤ fieldLeak p a :=
  mul_nonneg (mul_nonneg (mul_nonneg g.ha (productScale_nonneg p)) g.wpos.le) g.wpos.le

theorem Moderate.field_leak (h : Moderate p φ) (hB : 1 ≤ p.B)
    (hD : D ∈ Ioc 0 (Real.exp (-1))) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), fieldLeak p (drive p D e) * |φ e| ≤ η := by
  have hi := (Moderate.const hB (productScale p*slowWidth p*slowWidth p)).mul h
  filter_upwards [hi.drive_small hB hD hη,self_mem_nhdsWithin] with e he h₀
  have hp := drive_pos hB hD.1 h₀
  rw [abs_mul] at he
  exact le_trans (le_of_eq (show _ = drive p D e *
      (productScale p*slowWidth p*slowWidth p*|φ e|) by unfold fieldLeak; ring))
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
      (abs_nonneg _)) hp.le).trans he)

def lastLoad (p : Data) (n : ℕ) (e a : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (m₀ : Frame) (c : W) :=
  feedback p n e a (sPart (rootPath p n e φ κ₀ c)) (m₀.τ c)

namespace CenterChart
variable (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
    (hc : c ∈ coreBall p e R)
include g hc

theorem force_bound :
    ‖lastLoad p n e a φ κ₀ m₀ c‖ ≤ fieldLeak p a := by
  have hh := (g.slow hc).bound _ (Ioo_subset_Icc_self (g.step hc))
  refine (slowProduct_norm g.box.hh g.box.hL g.box.ha _ _).trans ?_
  have hp := mul_nonneg g.box.ha (productScale_nonneg p)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh hp) hh (norm_nonneg _)
    (mul_nonneg hp g.box.wpos.le)

theorem speed_cut (hs : fieldLeak p a ≤ 1) :
    ‖P m (stoppedSpeed p n e m₀ c).snd‖ ≤ 2 := by
  have h₀ : ‖P m ((stoppedSpeed p n e m₀ c).snd - lastLoad p n e a φ κ₀ m₀ c)‖ ≤
      A₀ * ‖(lastField p n e m₀ c).snd‖ := by
    apply norm_le_of_coords_mul (by norm_num [A₀])
    intro j
    rw [P_apply,g.cut.keeps_iff]
    split
    · rename_i hj
      rw [lp.coeFn_sub,Pi.sub_apply,g.slow_speed hc,lastLoad,add_sub_cancel_right,abs_mul,abs_neg,
        abs_of_nonneg (mul_nonneg g.box.he.1.le (μ_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right (g.cut.upper j hj) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (by norm_num [A₀]) (abs_nonneg _)
  rw [P_sub] at h₀
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₀
    ((norm_P_le _ _).trans ((g.force_bound hc).trans hs))).trans ?_)
  unfold A₀
  linarith [g.slow_end hc,g.quad.toQuadSpace.radius]

end CenterChart

end FoldManifolds

