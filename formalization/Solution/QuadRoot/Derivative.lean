module
public import Solution.QuadRoot.Load
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shifted fast elliptic equation at every label
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}

def baseDev (p : Data) (n : ℕ) (κ₀ : Critical) (c : W) :=
  baseLift p n κ₀ c - flat (ub p)

def entryColumn (p : Data) (n : ℕ) (κ₀ : Critical) (c : W) :=
  fderiv ℝ (baseLift p n κ₀) c

def EntryRow (p : Data) (n : ℕ) (w v f : X) : Prop :=
  ∀ j, (μ p j - pb p) * v j = (fastProduct p n (fastSlope w) v + f) j

def initialForce (p : Data) (n : ℕ) (c v : W) :=
  qb p • ext (clip n v) - (4:ℝ) • fastProduct p n (ext (clip n c)) (ext (clip n v))

namespace QuadCase
variable (h : QuadCase p)
include h

theorem load_diff (g : RootPatch p δ) (hx : y₂ ∈ ball (rootState p) δ) (z : E) :
    fderiv ℝ (rootLoad p) y₂ z =
      mulX p (fastSlope y₂.fst) z.fst + mulX p (slowSlope y₂.snd) z.snd - pb p • z.fst := by
  have hd := ((g.smooth _ hx).differentiableAt (by simp)).hasFDerivAt.sub
    (pb p • fastCL).hasFDerivAt
  refine (DFunLike.congr_fun hd.fderiv z).trans ?_
  rw [sub_apply,
    h.differential]
  rfl

theorem entry_row (g : RootDomain p δ) (hg : EntranceData p n κ₀)
    (hc : ‖c‖ < 2*p.r) (v₀ : W) :
    EntryRow p n (baseDev p n κ₀ c) (entryColumn p n κ₀ c v₀) (initialForce p n c v₀) := by
  intro j
  refine (g.linear_row hg hc v₀ j).trans ?_
  rw [h.load_diff (y₂ := pairLift p n κ₀ c) g.toRootPatch (g.inside hg (clip_mem_ballN n hc)),pairLift_derivative hg hc]
  change P n (mulX p (fastSlope (baseLift p n κ₀ c)) (entryColumn p n κ₀ c v₀) +
    mulX p (slowSlope (flat p.b + ext (clip n c))) (ext (clip n v₀)) -
    pb p • entryColumn p n κ₀ c v₀) j = _
  apply congrArg (fun x : X => x j)
  have h₁ : fastSlope (baseLift p n κ₀ c) = fastSlope (baseDev p n κ₀ c) + flat (pb p) := by
    rw [fastSlope,fastSlope,baseDev,smul_sub,h.first,entryGap,neg_mul,neg_neg,
      show flat (2 * ub p) = (2:ℝ) • flat (ub p) from flatLI.map_smul _ _,sub_add_cancel]
  have h₂ : slowSlope (flat p.b + ext (clip n c)) = flat (qb p) - (4:ℝ) • ext (clip n c) := by
    rw [slowSlope,h.second,show -(1+4*p.b) = -1 - 4*p.b by ring,show flat (-1 - 4*p.b) =
      flat (-1) - flat (4*p.b) from flatLI.map_sub _ _,show flat (4*p.b) = (4:ℝ) • flat p.b
        from flatLI.map_smul _ _,smul_add,sub_add_eq_sub_sub]
  rw [h₁,h₂,mulX_add_left h.hh h.length,mulX_sub_left h.hh h.length,
    mulX_flat h.hh h.length,mulX_flat h.hh h.length,mulX_smul_left h.hh h.length,
    P_sub,P_add,P_add,P_sub,P_smul,P_smul,P_smul,← ext_clip,clip_idem]
  unfold initialForce fastProduct
  abel

end QuadCase

end FoldManifolds
