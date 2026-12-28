module
public import Solution.OrdersUp.Uniform
public import Solution.Observed.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-time variations on the low labels of an actual launch
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}

structure ColumnData (p : Data) (l : ℕ) (K b C M δ N e : ℝ) (A : ℝ → ℝ) : Prop where
  force : ForceJets p l K b C M
  root : RootStability p δ N
  launch : LaunchTime p e (past p e)
  scalar : |A (past p e)| ≤ p.d

def rootPath (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical) (u : W) :=
  bare p n e (past p e) (A (past p e)) κ u

def rootCol (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical) (t : ℝ) (u : W) :=
  fderiv ℝ (fun v => rootPath p n e A κ v t) u

def rootTime (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (κ : Critical) (u : W) (t : ℝ) :=
  deriv (rootPath p n e A κ u) t

theorem clip_low (hn : J p e ≤ n) (hu : low p e u = u) : clip n u = u :=
  clip_nested (J_pos _ _) hn hu

namespace ColumnData
variable (h : ColumnData p l K b C M δ N e A) (hg : EntranceData p n κ)
include h hg

theorem start (hu : u ∈ ballN n (2*p.r)) (hl : low p e u = u) :
    LowStart p n e A κ u (rootPath p n e A κ u) := by
  obtain ⟨hy,hz⟩ := h.launch.solution h.force hg (A (past p e)) hu.2
  refine ⟨h.launch.small,h.launch.one,h.scalar,hg,hu,hl,hz,?_⟩
  rw [rootPath,hy,plainSeed,baseLift_apply hu,hu.1]
  rfl

theorem change (hu : ‖u‖ < 2*p.r) (hv : ‖u'‖ < 2*p.r) (ht : t ∈ stepInterval p e) :
    ‖rootCol p n e A κ t u - rootCol p n e A κ t u'‖ ≤ freeBend p l b C M N e * ‖u-u'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
    _ (mul_nonneg (h.root.bend_nn h.force h.launch) (norm_nonneg _))
  intro v
  exact h.root.free_change h.force h.launch hg _ hu hv v ht

theorem taylor (hu : ‖u‖ < 2*p.r) (hv : ‖u'‖ < 2*p.r) (ht : t ∈ stepInterval p e) :
    ‖rootPath p n e A κ u' t - rootPath p n e A κ u t - rootCol p n e A κ t u (u'-u)‖ ≤
      freeBend p l b C M N e * ‖u'-u‖^2 := by
  refine quadratic_remainder (u := fun v => rootPath p n e A κ v t)
    (A := rootCol p n e A κ t) (convex_ball 0 (2*p.r))
    (mem_ball_zero_iff.mpr hu) (mem_ball_zero_iff.mpr hv) (h.root.bend_nn h.force h.launch)
    (fun v h₀ => (h.launch.labels h.force hg (A (past p e)) (mem_ball_zero_iff.mp h₀) ht).hasFDerivAt)
    (fun v h₀ => h.change hg (mem_ball_zero_iff.mp h₀) hu ht)

end ColumnData

end FoldManifolds

