module
public import Solution.LeastGain.Energy
public import Solution.LiftBounds.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support and differential equations of the starting columns at a finite rank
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
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {r₀ l₀ H₀ H₁ a₀ b₀ : ℝ} {i I J' : ℕ}

theorem retained_of_deriv {f : W → E} {T : W →L[ℝ] E}
    (h : HasFDerivAt f T u) (hr : ∀ᶠ y in 𝓝 u, retained n (f y)) (w : W) :
    retained n (T w) := by
  have hf := fastCL.hasFDerivAt.comp u h
  have hs := slowCL.hasFDerivAt.comp u h
  have ha := (projectionCL n).hasFDerivAt.comp u hf
  have hb := (projectionCL n).hasFDerivAt.comp u hs
  exact ⟨DFunLike.congr_fun ((ha.congr_of_eventuallyEq (hr.mono fun _ hy => hy.1.symm)).unique hf) w,
    DFunLike.congr_fun ((hb.congr_of_eventuallyEq (hr.mono fun _ hy => hy.2.symm)).unique hs) w⟩

theorem LaunchTime.finite_column (h : LaunchTime p e τ) (g : ForceJets p l K b C M)
    (hg : EntranceData p n κ) (a : ℝ) (hu : ‖u‖ < 2*p.r) (w : W) :
    let Y := bare p n e τ a κ u
    let V := freeColumn p n e τ a κ u w
    Evolution p n e τ (last p e) V (fun s => rhsJac p n e s (Y s) (0,V s)) := by
  have hi := h.columns g hg a hu w
  refine ⟨hi.1,hi.2.1,hi.2.2.1,fun s hs => ?_,hi.2.2.2.2⟩
  apply retained_of_deriv (h.labels g hg a hu hs).hasFDerivAt
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with y hy
  exact ((h.solution g hg a hy).2.fluc hs).1

theorem ColumnData.final_small (h : ColumnData p l K b C M δ N e A)
    (hg : EntranceData p n κ) (hn : 0 < n) (hu : ‖u‖ < 2*p.r) (ht : t ∈ stepInterval p e)
    (hh : a+1+(forceLip p l b C)^2+(forceLip p l b C)^2*(t-past p e) < H)
    (hf : H ≤ μ p i) (hs : H ≤ e*μ p j)
    (hr : FinalRows i j (rootCol p n e A κ t u u')) :
    ‖rootCol p n e A κ t u u'‖ ≤
      Real.exp (-(a*(t-past p e)))*((rootLip p+1)*‖u'‖) := by
  have hy := (h.launch.finite_column h.force hg (A (past p e)) hu u').restrict
    le_rfl ht.1 ht.2
  have he := h.launch.small.1.le
  have hx := hr.large (hy.2.2.2.1 _ (right_mem_Icc.mpr ht.1)) hn he hf hs
  refine (hy.terminal_decay hn he (sq_nonneg _) (fun s hs' => ?_) hh hx).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  · have h₀ := Icc_subset_Icc_right ht.2 hs'
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (h.force.lipschitz_field h.launch.small h₀ n
        (bare p n e (past p e) (A (past p e)) κ u s)
        (freeColumn p n e (past p e) (A (past p e)) κ u u' s)) 2
  rw [RootStability.free_start h.force h.launch hg _ hu]
  exact h.root.pair_norm hg hu u'

end FoldManifolds

