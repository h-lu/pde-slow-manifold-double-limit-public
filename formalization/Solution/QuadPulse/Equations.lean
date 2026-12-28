module
public import Solution.QuadPulse.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uncut variations on the entire time interval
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

def quadFast (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W) (t : ℝ) :=
  (rootCol p n e φ κ₀ t c v).fst
def quadSlow (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (κ₀ : Critical) (c v : W) (t : ℝ) :=
  (rootCol p n e φ κ₀ t c v).snd

def crossLoad (p : Data) (n : ℕ) (e : ℝ) (Y : Path) (z : ℝ → X) (t : ℝ) :=
  fastProduct p n (crossFactor p e Y t) (z t)

structure QuadLaunch (p : Data) (d₀ n : ℕ) (K b C M δ N e a u : ℝ) (φ : ℝ → ℝ)
    (κ₀ : Critical) (c : W) : Prop extends ColumnData p d₀ K b C M δ N e φ where
  quad : QuadCase p
  slow : SlowBox p e a
  branch : EntranceData p n κ₀
  label : ‖c‖ < 2*p.r
  stop : u ∈ stepInterval p e
  openBox : ∀ t ∈ Icc (past p e) u, ‖(rootPath p n e φ κ₀ c t).fst‖ < p.d ∧
    ‖(rootPath p n e φ κ₀ c t).snd‖ < p.d

namespace QuadLaunch
variable (g : QuadLaunch p d₀ n K b C M δ N e a u φ κ₀ c)
include g

theorem pulse (v : W) :
    Evolution p pde e (past p e) u (fun t => rootCol p n e φ κ₀ t c v)
      (quadJac p n e a (rootPath p n e φ κ₀ c) (fun t => rootCol p n e φ κ₀ t c v)) := by
  have hv := g.launch.columns g.force g.branch (φ (past p e)) g.label v
  refine (Evolution.restrict hv le_rfl g.stop.1 g.stop.2).change_source ?_
  intro t ht
  exact (g.quad.jac g.slow g.force (Icc_subset_Icc_right g.stop.2 ht)
    (g.openBox _ ht).1 (g.openBox _ ht).2 n (fun t => rootCol p n e φ κ₀ t c v))

theorem fast_eq (v : W) :
    FastDriven p n (past p e) u (fastFactor (rootPath p n e φ κ₀ c))
      (quadFast p n e φ κ₀ c v) (crossLoad p n e (rootPath p n e φ κ₀ c)
        (quadSlow p n e φ κ₀ c v)) := (g.pulse v).fast_heat

theorem slow_eq (v : W) :
    SlowLinear p n e a (past p e) u
      (fun t => fastSlope (restoreSlow p e (sPart (rootPath p n e φ κ₀ c)) t))
      (quadSlow p n e φ κ₀ c v) := by
  refine ⟨(g.pulse v).slow_heat,fun t ht => ?_⟩
  rw [fastSlope_norm]
  exact mul_le_mul_of_nonneg_left (g.slow.size (Icc_subset_Icc_right g.stop.2 ht)
    ((g.openBox _ ht).2.le.trans (by linarith [g.slow.hd]))) (by norm_num)

end QuadLaunch

end FoldManifolds
