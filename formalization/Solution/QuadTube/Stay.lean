module
public import Solution.QuadTube.Above
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fast potential and both fields on an entire closed launch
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

def fastFactor (Y : Path) (t : ℝ) := fastSlope (Y t).fst
def crossFactor (p : Data) (e : ℝ) (Y : Path) (t : ℝ) :=
  slowSlope (restoreSlow p e (sPart Y) t)

structure QuadOrbit (p : Data) (e R A u : ℝ) (Y : Path) : Prop where
  step : QuadStep p e R A
  stop : u ∈ stepInterval p e
  cont : ContinuousOn Y (Icc (past p e) u)
  fast : ∀ t ∈ Icc (past p e) u, |aMean (Y t)| < A ∧ ‖Q (Y t).fst‖ < 12*R
  slow : ∀ t ∈ Icc (past p e) u, (Y t).snd 0 = 0 ∧ ‖(Y t).snd‖ ≤ 2*R

namespace QuadOrbit
variable (g : QuadOrbit p e R A u Y)
include g

theorem size (ht : t ∈ Icc (past p e) u) :
    ‖(Y t).fst‖ ≤ A+12*R ∧ ‖(Y t).snd‖ ≤ 2*R :=
  ⟨(norm_by_mean _).trans (add_le_add (g.fast _ ht).1.le (g.fast _ ht).2.le),(g.slow _ ht).2⟩

theorem vibration (ht : t ∈ Icc (past p e) u) : ‖Q (fastFactor Y t)‖ ≤ 24*R := by
  rw [fastFactor,fastSlope,Q_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [(g.fast _ ht).2]

theorem box : FastBox p (past p e) u (fastFactor Y) := by
  refine ⟨g.step.hh,g.step.hπ,g.stop.1,(continuousOn_const (c := (2:ℝ))).smul
    (fastCL.continuous.comp_continuousOn g.cont),fun t ht => ?_⟩
  have hm : |fastFactor Y t 0| ≤ 2*A := by
    rw [fastFactor,fastSlope,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (g.fast _ ht).1.le (by norm_num)
  refine (multSize_bound hm (g.vibration ht)).trans ?_
  linarith only [g.step.smallA,g.step.slope]

theorem slow_size (ht : t ∈ Icc (past p e) u) :
    multSize p (crossFactor p e Y t) ≤ 3/2 := by
  have h₁ : |crossFactor p e Y t 0| ≤ 1+8*p.b := by
    rw [crossFactor,slowSlope,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,restoreSlow,lp.coeFn_add,Pi.add_apply,sPart,(g.slow _ ht).1,add_zero]
    refine (abs_sub _ _).trans ?_
    norm_num [abs_mul]
    linarith [clock_le p g.step.hh g.step.he (Icc_subset_Icc_right g.stop.2 ht)]
  have h₂ : ‖Q (crossFactor p e Y t)‖ ≤ 8*R := by
    rw [crossFactor,slowSlope,Q_sub,Q_flat,zero_sub,norm_neg,Q_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4),restoreSlow,Q_add,Q_flat,zero_add,sPart]
    linarith [norm_Q_le (Y t).snd,(g.slow _ ht).2]
  exact (multSize_bound h₁ h₂).trans (by linarith only [g.step.toQuadCase.depth,g.step.slope])

end QuadOrbit

end FoldManifolds
