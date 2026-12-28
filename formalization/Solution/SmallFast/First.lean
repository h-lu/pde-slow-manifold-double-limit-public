module
public import Solution.SmallFast.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fast response to the initial layer over the first unit of time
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
variable {σ₀ ε δ γ κ α β θ η D' P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}
variable {P₁ P₂ : Col} {v₄ v₅ : D} {x₂ x₃ x₄ : E}


namespace Falling
variable (g : Falling p d₀ n K b C M δ N e a u R A φ κ₀ c v₀)
include g

theorem short_fast (hβ : 0 < β) (hb : β ≤ bulkRate p e)
    (ht : t ∈ Icc (past p e) u) (ht' : t ≤ past p e+1) :
    ‖quadFast p n e φ κ₀ c v₀ t‖ ≤
      2*‖entryColumn p n κ₀ c v₀‖ + 24/β := by
  have hi : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [g.quad.hh],le_rfl⟩
  have h₀ := (Diffusion.restrict (g.fast_eq v₀) le_rfl ht.1 ht.2).absorb_rows
    (S := fun _ => False) ⟨fun _ hj => hj.elim,fun j _ => μ_nonneg p j⟩
    (show (0:ℝ) ≤ 1/1000 by norm_num) (by linarith [ht.1])
    ((Area.exponential hβ (past p e) t).mul (show (0:ℝ) ≤ 6 by norm_num)) (fun r hr => by
      have hh := Icc_subset_Icc_right ht.2 hr
      have hv := FastDriven.loading g.orbit.box n hi 0 (quadFast p n e φ κ₀ c v₀)
        (crossLoad p n e (rootPath p n e φ κ₀ c) (quadSlow p n e φ κ₀ c v₀)) hh
      have hc := g.cross_bound hi (quadSlow p n e φ κ₀ c v₀) hh
      simp only [roll_norm hi.2,zero_mul,Real.exp_zero,one_mul,lower_self] at hv hc
      linarith only [hv,hc,g.slow_short hb hh]) t (right_mem_Icc.mpr ht.1)
  rw [edgeNorm_forward,g.fast_seed] at h₀
  exact h₀.trans_eq (by ring)

end Falling

end FoldManifolds
