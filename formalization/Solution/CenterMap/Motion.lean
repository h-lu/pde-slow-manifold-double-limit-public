module
public import Solution.CenterMap.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifying both time derivatives without differentiating the heat operator at zero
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

theorem launched :
    LowStart p n e φ κ₀ c (rootPath p n e φ κ₀ c) :=
  g.root.data.start g.root.entrance (g.room hc.1 (g.open_mem hc).2) hc.1

theorem slow :
    SlowBranch p n e a (past p e) (last p e) (sPart (rootPath p n e φ κ₀ c)) :=
  (g.launched hc).slow_branch g.box (by linarith [hc.2,g.quad.margin])

theorem fast_speed : aMean (stoppedSpeed p n e m₀ c) ≤ 1 := by
  obtain ⟨F,hF,hx⟩ := (g.launched hc).evolution
  have hs := g.step hc
  have hv := (hF.ode hs 0).1
  rw [μ_zero,neg_zero,zero_mul,zero_add] at hv
  have he : aMean (stoppedSpeed p n e m₀ c) = (F (m₀.τ c)).fst 0 :=
    (aMeanCL.hasFDerivAt.comp_hasDerivAt _ (g.root_time hc)).unique hv
  have hw := (g.track hc).openBox _ (right_mem_Icc.mpr hs.1.le)
  have hh := (g.track hc).orbit.fast _ (right_mem_Icc.mpr hs.1.le)
  have hl := (g.track hc).orbit.slow _ (right_mem_Icc.mpr hs.1.le)
  rw [he,g.quad.toQuadCase.force_at _ (hx _ (Ioo_subset_Icc_self hs)).2 g.box.cut
    g.box.hd hw.1.le hw.2.le]
  exact (le_abs_self _).trans (g.quad.toQuadSpace.loaded_mean n
    (clock_le p g.quad.hh g.box.he (Ioo_subset_Icc_self hs)) hh.1.le hh.2.le hl.2 hl.1)

theorem slow_speed (j : ℕ) :
    (stoppedSpeed p n e m₀ c).snd j =
      -(e * μ p j) * (lastField p n e m₀ c).snd j +
        feedback p n e a (sPart (rootPath p n e φ κ₀ c)) (m₀.τ c) j := by
  rw [g.end_value hc]
  exact ((slowRow j).hasFDerivAt.comp_hasDerivAt _ (g.root_time hc)).unique
    ((g.slow hc).ode.ode _ (g.step hc) j)

theorem slow_end : ‖(lastField p n e m₀ c).snd‖ ≤ 2*R := by
  rw [g.end_value hc]
  exact ((g.track hc).orbit.slow _ (right_mem_Icc.mpr (g.step hc).1.le)).2

end CenterChart

end FoldManifolds

