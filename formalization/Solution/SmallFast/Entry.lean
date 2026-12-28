module
public import Solution.SmallFast.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smallness of the entry derivative by separating a fixed finite prefix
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

theorem entry_tiny (hD : 0 < D₀) (hR : entryLoss p*R ≤ D₀/8000)
    (hm : 0 < m) (hμ : 2 ≤ D₀/8000*μ p m)
    (hf : (q p m)^p.h*bulkSize p*grain p e ≤ D₀/8000) :
    ‖entryColumn p n κ₀ c v₀‖ ≤ D₀/2000 := by
  have hi := g.quad.entry_high g.root.toRootDomain g.branch g.label
    (i := p.h) ⟨by linarith [g.quad.hh],le_rfl⟩ v₀ (by positivity) hμ
  rw [lower_self,lower_self,norm_ext] at hi
  have hr := (mul_le_mul_of_nonneg_left g.radius g.quad.loss_nn).trans hR
  have hp := prefix_recover (i := -p.h) (p := p) (by linarith [g.quad.hh]) hm (ext v₀)
  rw [show (p.h - -p.h)/2 = p.h by ring] at hp
  have hd := (hp.trans (mul_le_mul_of_nonneg_left g.weak_label
    (Real.rpow_pos_of_pos (q_pos _ _) _).le))
  rw [← mul_assoc] at hd
  have hn := mul_le_of_le_one_right
    (show 0 ≤ D₀/8000+entryLoss p*‖c‖ from add_nonneg (by positivity)
      (mul_nonneg g.quad.loss_nn (norm_nonneg _))) g.upper
  linarith only [hi,hr,hd,hf,hn]

end Falling

theorem choose_prefix (hπ : p.L = Real.pi) (hD : 0 < D₀) :
    ∃ m : ℕ, 0 < m ∧ 2 ≤ D₀/8000*μ p m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(D₀/8000))
  have hi := (div_lt_iff₀' (by positivity : 0 < D₀/8000)).mp hm
  have hp : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hm)
  refine ⟨m,hp,?_⟩
  rw [μ_pi _ hπ]
  exact hi.le.trans (mul_le_mul_of_nonneg_left (by
    nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hp]) (by positivity))

end FoldManifolds

