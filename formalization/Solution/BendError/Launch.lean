module
public import Solution.Bend.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The displaced orbit stays strictly inside both cutoffs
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


variable {W₃ W₄ W₅ W₆ : X} {χ Λ₀ : ℝ} {V₄ V₅ : Path}

theorem shift_delta (c : W) (d : ℝ) (v : W) : shiftBy c d v - c = d • v := add_sub_cancel_left _ _

theorem shift_size (hv : ‖v₀‖ ≤ 1) (c : W) (d : ℝ) : ‖shiftBy c d v₀ - c‖ ≤ |d| := by
  rw [shift_delta,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hv

theorem FastDirection.along (g : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀)
    (hr : R < p.r) (hd : d ≠ 0) (h₁ : |d| ≤ R)
    (h₂ : freeCost p d₀ b C e * |d| ≤ R) :
    Along p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ d := by
  have hv := shift_size g.upper c d
  have hc : ‖shiftBy c d v₀‖ < 2*p.r := by
    linarith only [norm_le_norm_sub_add (shiftBy c d v₀) c,g.radius,hv,h₁,hr]
  refine ⟨g,hd,⟨g.toColumnData,g.quad,g.slow,g.branch,hc,g.stop,fun t ht => ?_⟩⟩
  let x := rootPath p n e φ κ₀ (shiftBy c d v₀) t
  let y := rootPath p n e φ κ₀ c t
  have hxy : ‖x-y‖ ≤ R := (g.root.free_value g.force g.launch g.branch _ hc g.label
    (Icc_subset_Icc_right g.stop.2 ht)).trans ((mul_le_mul_of_nonneg_left hv
      (g.root.free_pos _ _ _ _).le).trans h₂)
  have hf : ‖x.fst-y.fst‖ ≤ R := (WithLp.norm_fst_le _ _).trans hxy
  have hs : ‖x.snd-y.snd‖ ≤ R := (WithLp.norm_snd_le _ _).trans hxy
  have hh : ‖y.fst‖ ≤ A+12*R ∧ ‖y.snd‖ ≤ 2*R := g.orbit.size ht
  change ‖x.fst‖ < _ ∧ ‖x.snd‖ < _
  constructor
  · linarith only [norm_le_norm_sub_add x.fst y.fst,hf,hh.1,g.orbit.step.room,g.orbit.step.posR]
  · linarith only [norm_le_norm_sub_add x.snd y.snd,hs,hh.2,g.orbit.step.room,g.orbit.step.posR,
      g.orbit.step.positive]

end FoldManifolds

