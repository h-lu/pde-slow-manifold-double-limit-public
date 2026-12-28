module
public import Solution.Swing.Shear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the signed label shift at a center with controlled full normal width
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
variable {d' : ℝ}
variable {L₁ : E →L[ℝ] ℝ} {P₃ P₄ : Col} {v₆ v₇ : D}

def Rotates (p : Data) (e u : ℝ) (P₁ P₂ : Col) :=
  ∃ (L : E →L[ℝ] ℝ) (V : E) (χ : ℝ),
    Detector P₁ L (1/2) (bendRatioBound p) ∧ Shear P₁ P₂ L V χ (normalWidth p e u) e

theorem NearUnit.rotate (h : NearUnit p n e E₀ φ κ₀ u c P₁ v₄)
    (hg : FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c (unitLabel p e v₄))
    (hr : BendSpace p R D₀) (hs : SwingRoom p e u) (hu : past p e+bendWait p ≤ u)
    (hn : ∀ w : X, w 0 = 1 → ∀ (v : D) (d : ℝ),
      normalWidth p e u * |d| ≤ ‖P₁ v + d • pt w 0‖)
    (ha : ∀ d : ℝ, d ≠ 0 → |d| ≤ leastSize P₁*(swingPrice p e+1) →
      Accurate p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c (unitLabel p e v₄) d) :
    ∃ c', ‖c'-c‖ ≤ leastSize P₁*swingPrice p e ∧ low p e c' = c' ∧
      Rotates p e u P₁ (bentMap p n e φ κ₀ c c' u P₁) := by
  obtain ⟨y,hy⟩ := hg.orbit.box.homogeneous n
  have he := h.basis.ep
  have hp := h.split.least_pos
  have h₀ := swingPrice_pos p he.1
  have h₁ := ha (leastSize P₁) hp.ne' (by
    rw [abs_of_pos hp]
    exact le_mul_of_one_le_right hp.le (by linarith))
  have hl := h.detector h₁ hy hr
  have hm := normalWidth_range he hg.stop.1
  obtain ⟨χ,hχ,hk⟩ := hl.rotate hy.tip.2 he.1 hm.1 (swingCap_ge he hg.stop.1)
    (swingCap_eq he hg.stop.1).ge
  have hh := zero_lt_one.trans_le hl.cost
  let d := swingStep p e u P₁ y χ
  have hd : d ≠ 0 := hy.swing_ne h.split (abs_pos.mp ((by positivity :
    0 < 1/(2*bendRatioBound p)).trans_le hχ.1))
  have hi : |d| ≤ leastSize P₁*swingPrice p e :=
    (hy.swing_bound h.split hχ.2).trans (mul_le_mul_of_nonneg_left
      (swing_price he.1 hg.stop.2) hp.le)
  have h₂ := ha d hd (hi.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hp.le))
  refine ⟨shiftBy c d (unitLabel p e v₄),(shift_size hg.upper c d).trans hi,?_,_,_,χ,
    hl,fun v a => hn _ hy.tip.1 v a,hy.tip.2,hm,he,hk,?_⟩
  · rw [shiftBy,low,clip_add,show clip (J p e) c = c from hg.finite,
      show clip (J p e) (d • unitLabel p e v₄) =
        d • clip (J p e) (unitLabel p e v₄) from (clipCL _).map_smul _ _]
    rw [show clip (J p e) (unitLabel p e v₄) = _ from unitLabel_fixed p e v₄]
  · exact h₂.swing_fit h₁ hy h.split hu hs hχ.2 rfl

end FoldManifolds

