module
public import Solution.Bend.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear identities for the two projected source differences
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

namespace QuadCase
variable (h : QuadCase p)
include h

theorem fast_difference (n : ℕ) (r : ℝ) (w v x y : E) (b : ℝ) :
    b • ((fastProduct p n (fastSlope w.fst) x.fst +
      fastProduct p n (slowSlope (flat r+w.snd)) x.snd) -
      (fastProduct p n (fastSlope v.fst) y.fst +
      fastProduct p n (slowSlope (flat r+v.snd)) y.snd)) =
      fastProduct p n (fastSlope v.fst) (b • (x-y)).fst +
      (bendLoad p n (b • (w-v)) x +
      fastProduct p n (slowSlope (flat r+v.snd)) (b • (x-y)).snd) := by
  have ht : fastSlope (b • (w.fst-v.fst)) = b • (fastSlope w.fst-fastSlope v.fst) := by
    rw [fastSlope,fastSlope,fastSlope,← smul_sub,smul_comm]
  have hs : slowSlope (flat r+w.snd)-slowSlope (flat r+v.snd) =
      -((4:ℝ) • (w.snd-v.snd)) := by
    unfold slowSlope
    rw [sub_sub_sub_cancel_left,← smul_sub,add_sub_add_left_eq_sub,← neg_sub w.snd v.snd,smul_neg]
  have hf : fastProduct p n (slowSlope (flat r+w.snd)) x.snd -
      fastProduct p n (slowSlope (flat r+v.snd)) x.snd =
      -((4:ℝ) • fastProduct p n (w.snd-v.snd) x.snd) := by
    rw [← fastProduct_sub h.hh h.length,hs,← neg_smul,fastProduct_smul h.hh h.length,neg_smul]
  simp only [WithLp.smul_fst,WithLp.smul_snd,WithLp.sub_fst,WithLp.sub_snd,bendLoad,ht,
    fastProduct_scale h.hh h.length,fastProduct_sub_right h.hh h.length,
    fastProduct_smul h.hh h.length,smul_comm (4:ℝ) b]
  rw [fastProduct_sub h.hh h.length,← (neg_eq_iff_eq_neg.mpr hf)]
  simp only [smul_sub,smul_add,smul_neg]
  abel

theorem slow_difference (n : ℕ) (a b : ℝ) (w v x y : X) (r : ℝ) :
    b • (slowProduct p n a (fastSlope (flat r+w)) x -
      slowProduct p n a (fastSlope (flat r+v)) y) =
      slowProduct p n a (fastSlope (flat r+v)) (b • (x-y)) +
      slowProduct p n a (fastSlope (b • (w-v))) x := by
  have ht : fastSlope (b • (w-v)) =
      b • (fastSlope (flat r+w)-fastSlope (flat r+v)) := by
    rw [fastSlope,fastSlope,fastSlope,← smul_sub,add_sub_add_left_eq_sub,smul_comm]
  rw [ht,slowProduct_scale h.hh h.length,slowProduct_sub_right h.hh h.length,
    slowProduct_comm (b • _) x,slowProduct_scale h.hh h.length,slowProduct_comm x,
    slowProduct_sub h.hh h.length,← smul_add]
  congr 1
  abel

end QuadCase

end FoldManifolds
