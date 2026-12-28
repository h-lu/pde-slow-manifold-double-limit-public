module
public import Solution.QuadPulse.Norms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact zero mode in the slow variation and the cross force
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

theorem QuadLaunch.slow_zero (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c)
    (v : W) (ht : t ∈ Icc (past p e) u) : quadSlow p n e φ κ₀ c v t 0 = 0 := by
  let z := quadSlow p n e φ κ₀ c v
  have hd := (g.slow_eq v).ode
  have hc : ContinuousOn (fun r => z r 0) (Icc (past p e) u) :=
    (coeffCL 0).continuous.comp_continuousOn hd.cont
  have h₀ : z (past p e) 0 = 0 := by rw [show z = quadSlow p n e φ κ₀ c v from rfl,
    g.slow_seed,ext_zero_apply]
  have hz (r) (hr : r ∈ Ioo (past p e) u) : HasDerivAt (fun s => z s 0) 0 r := by
    have hw := hd.ode r hr 0
    rw [slowRate,μ_zero,mul_zero,neg_zero,zero_mul,zero_add,slowAction,slowProduct,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,P_apply,Q_vanish,ite_self,mul_zero] at hw
    exact hw
  apply le_antisymm (nonpos_of_deriv_on_positive hc h₀.le (fun r hr _ =>
    ⟨0,le_rfl,hz _ hr⟩) ht)
  exact neg_nonpos.mp (nonpos_of_deriv_on_positive (φ := fun r => -(z r 0)) hc.neg (neg_nonpos.mpr h₀.ge)
    (fun r hr _ => ⟨_,neg_nonpos.mpr le_rfl,(hz _ hr).neg⟩) ht)

theorem QuadOrbit.cross_Q (g : QuadOrbit p e R A u Y) (ht : t ∈ Icc (past p e) u) :
    ‖Q (crossFactor p e Y t)‖ ≤ 8*R := by
  rw [crossFactor,slowSlope,Q_sub,Q_flat,zero_sub,norm_neg,Q_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4),restoreSlow,Q_add,Q_flat,zero_add,sPart]
  linarith [norm_Q_le (Y t).snd,(g.slow _ ht).2]

theorem QuadTrack.cross_mean (g : QuadTrack p d₀ n K b C M δ N e a u R A φ κ₀ c)
    (v : W) (ht : t ∈ Icc (past p e) u) :
    |crossLoad p n e (rootPath p n e φ κ₀ c) (quadSlow p n e φ κ₀ c v) t 0| ≤
      8*R * ‖lower p (-p.h) (quadSlow p n e φ κ₀ c v t)‖ := by
  have hd := mean_bound_center (n := n) g.quad.hh g.quad.length
    (crossFactor p e (rootPath p n e φ κ₀ c) t) (quadSlow p n e φ κ₀ c v t)
  rw [g.slow_zero _ ht,mul_zero,sub_zero] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (g.orbit.cross_Q ht) (norm_nonneg _))

end FoldManifolds
