module
public import Solution.History.VariationJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform derivative bounds on a convex set, including its boundary
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

structure JetBounds (S : Set V) (k : ℕ) (M : ℝ) (u : V → Y) : Prop where
  nn : 0 ≤ M
  smooth : ∀ x ∈ S, ContDiffAt ℝ k u x
  bound : ∀ x ∈ S, ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i u x‖ ≤ M

namespace JetBounds
variable {u : V → Y} {m : ℕ}

theorem norm_le (h : JetBounds S k M u) (hx : x ∈ S) : ‖u x‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound x hx 0 (Nat.zero_le k)

theorem cont (h : JetBounds S k M u) : ContinuousOn u S :=
  fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt

theorem mono (h : JetBounds S k M u) (hk : m ≤ k) (hm : M ≤ N) : JetBounds S m N u :=
  ⟨h.nn.trans hm,fun x hx => (h.smooth x hx).of_le (by exact_mod_cast hk),
    fun x hx i hi => (h.bound x hx i (hi.trans hk)).trans hm⟩

theorem derivative (h : JetBounds S (k+1) M u) : JetBounds S k M (fderiv ℝ u) := by
  refine ⟨h.nn,fun x hx => (h.smooth x hx).fderiv_right (by simp),fun x hx i hi => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bound _ hx _ (Nat.succ_le_succ hi)

theorem hasFDerivAt (h : JetBounds S (k+1) M u) (hx : x ∈ S) :
    HasFDerivAt u (fderiv ℝ u x) x :=
  ((h.smooth x hx).differentiableAt (by simp)).hasFDerivAt

theorem diff (h : JetBounds S (k+1) M u) (hc : Convex ℝ S) (hx : x ∈ S) (hz : z ∈ S) :
    ‖u z - u x‖ ≤ M*‖z-x‖ :=
  hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℝ u) (fun _ hy => (h.hasFDerivAt hy).hasFDerivWithinAt)
    (fun _ hy => h.derivative.norm_le hy) hx hz

theorem remainder (h : JetBounds S (k+2) M u) (hc : Convex ℝ S) (hx : x ∈ S) (hz : z ∈ S) :
    ‖u z - u x - fderiv ℝ u x (z-x)‖ ≤ M*‖z-x‖^2 :=
  quadratic_remainder hc hx hz h.nn (fun _ hy => h.hasFDerivAt hy)
    (fun _ hy => h.derivative.diff hc hx hy)

end JetBounds

theorem UniformJet.jetBounds {u : V → Y} (h : UniformJet S k M u)
    (ho : IsOpen S) (hc : Convex ℝ S) : JetBounds S k M u :=
  ⟨HistJet.nn h,fun _ hx => (h.smooth ho hc hx).1,fun _ hx => (h.smooth ho hc hx).2⟩

end FoldManifolds

