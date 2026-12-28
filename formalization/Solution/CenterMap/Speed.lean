module
public import Solution.CenterMap.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pulled back endpoint differentiates with the feedback as its sole time term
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

namespace CenterChart
variable (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
include g

variable (hc : c ∈ coreBall p e R)
include hc

theorem row_change (hl : low p e v₀ = v₀) (j : ℕ) :
    HasDerivAt (fun s => (lastField p n e m₀ (centerLine c v₀ s)).snd j)
      ((quadSlow p n e φ κ₀ c v₀ (m₀.τ c) +
          rowSlope n m₀ c v₀ • lastLoad p n e a φ κ₀ m₀ c) j -
        e*μ p j*rowSlope n m₀ c v₀*(lastField p n e m₀ c).snd j) 0 := by
  have hd := (slowRow j).hasFDerivAt.comp_hasDerivAt _ (g.change hc hl)
  have hx : slowRow j (rowSlope n m₀ c v₀ • stoppedSpeed p n e m₀ c +
      rootCol p n e φ κ₀ (m₀.τ c) c v₀) =
      (quadSlow p n e φ κ₀ c v₀ (m₀.τ c) + rowSlope n m₀ c v₀ •
        lastLoad p n e a φ κ₀ m₀ c) j -
      e*μ p j*rowSlope n m₀ c v₀*(lastField p n e m₀ c).snd j := by
    change (rowSlope n m₀ c v₀ • stoppedSpeed p n e m₀ c +
      rootCol p n e φ κ₀ (m₀.τ c) c v₀).snd j = _
    rw [WithLp.add_snd,WithLp.smul_snd,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,g.slow_speed hc,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,quadSlow,lastLoad]
    ring
  rw [hx] at hd
  exact hd

theorem recalled_diff (hl : low p e v₀ = v₀) :
    HasDerivAt (recalled p n m e m₀ ∘ centerLine c v₀)
      (pullHeat p e m (m₀.τ c) (quadSlow p n e φ κ₀ c v₀ (m₀.τ c) +
        rowSlope n m₀ c v₀ • lastLoad p n e a φ κ₀ m₀ c)) 0 := by
  have hd := pullHeat_deriv (p := p) (e := e) (m := m)
    (z := fun s => (lastField p n e m₀ (centerLine c v₀ s)).snd)
    (v := quadSlow p n e φ κ₀ c v₀ (m₀.τ c) + rowSlope n m₀ c v₀ • lastLoad p n e a φ κ₀ m₀ c)
    (g.rate hc v₀) (fun j _ => by rw [centerLine_zero]; exact g.row_change hc hl j)
  rw [Function.comp_apply (f := duration n m₀.τ),centerLine_zero,g.duration_eq hc] at hd
  exact hd

theorem recalled_cont : ContinuousAt (recalled p n m e m₀) c := by
  have hv := slowCL.continuous.continuousAt.comp (g.end_cont hc)
  have hh := (pullHeat_cont p e m).continuousAt.comp
    ((g.duration_diff hc).continuousAt.prodMk_nhds hv)
  exact hh

end CenterChart

end FoldManifolds
