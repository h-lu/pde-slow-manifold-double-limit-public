module
public import Solution.SmallGain.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact differences of the true label derivatives along a retained direction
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

def shiftBy (c : W) (d : ℝ) (v : W) := c+d • v

def bendLoad (p : Data) (n : ℕ) (x y : E) :=
  fastProduct p n (fastSlope x.fst) y.fst - (4:ℝ) • fastProduct p n x.snd y.snd

def pathDiff (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d t : ℝ) : E :=
  d⁻¹ • (rootPath p n e φ κ₀ (shiftBy c d v) t - rootPath p n e φ κ₀ c t)

def colDiff (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d t : ℝ) : W →L[ℝ] E :=
  d⁻¹ • (rootCol p n e φ κ₀ t (shiftBy c d v) - rootCol p n e φ κ₀ t c)

def bendFast (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d : ℝ) (w : W) (t : ℝ) : X := (colDiff p n e φ κ₀ c v d t w).fst
def bendSlow (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d : ℝ) (w : W) (t : ℝ) : X := (colDiff p n e φ κ₀ c v d t w).snd

def bendAt (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d : ℝ) (w : W) (t : ℝ) : X :=
  bendLoad p n (pathDiff p n e φ κ₀ c v d t) (rootCol p n e φ κ₀ t (shiftBy c d v) w)

def bendIdeal (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v w : W)
    (t : ℝ) : X :=
  bendLoad p n (rootCol p n e φ κ₀ t c v) (rootCol p n e φ κ₀ t c w)

def bendForce (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W)
    (d : ℝ) (w : W) (t : ℝ) : X :=
  bendAt p n e φ κ₀ c v d w t + crossLoad p n e (rootPath p n e φ κ₀ c)
    (bendSlow p n e φ κ₀ c v d w) t

structure Along (p : Data) (d₀ n : ℕ) (K b C M δ N e a u R A D₀ : ℝ) (φ : ℝ → ℝ)
    (κ₀ : Critical) (c v₀ : W) (d : ℝ) : Prop extends
    FastDirection p d₀ n K b C M δ N e a u R A D₀ φ κ₀ c v₀ where
  nz : d ≠ 0
  shifted : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ (shiftBy c d v₀)

theorem colDiff_apply (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical)
    (c v : W) (d t : ℝ) (w : W) :
    colDiff p n e φ κ₀ c v d t w =
      d⁻¹ • (rootCol p n e φ κ₀ t (shiftBy c d v) w - rootCol p n e φ κ₀ t c w) := rfl

end FoldManifolds
