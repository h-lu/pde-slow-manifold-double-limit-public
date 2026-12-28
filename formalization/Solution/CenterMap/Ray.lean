module
public import Solution.CenterMap.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the starter at the true stopping time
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
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

namespace CenterChart
variable (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
include g

variable (hc : c ∈ coreBall p e R)
include hc

theorem open_mem : c ∈ ballN n p.r := ⟨clip_low g.rank hc.1,hc.2.trans_lt g.radius⟩
theorem time : m₀.τ c ∈ Ioo 0 (horizon p e) := g.passage.time (g.open_mem hc)
theorem step : m₀.τ c ∈ Ioo (past p e) (last p e) :=
  g.on_step (Ioo_subset_Icc_self (g.time hc))
theorem duration_eq : duration n m₀.τ c = m₀.τ c := by
  rw [duration,(g.open_mem hc).1]
theorem end_value : lastField p n e m₀ c = rootPath p n e φ κ₀ c (m₀.τ c) := by
  rw [lastField,g.duration_eq hc,g.start_value hc.1 (g.open_mem hc).2
    (Ioo_subset_Icc_self (g.time hc))]

theorem track : QuadTrack p d₀ n K b C M δ N e a (m₀.τ c) R A φ κ₀ c := by
  refine g.root.data.tracked g.quad g.init g.box g.rank g.root.entrance hc.2
    (g.room hc.1 (g.open_mem hc).2).2 hc.1 (Ioo_subset_Icc_self (g.step hc)) ?_
  intro t ht
  rw [← g.start_value hc.1 (g.open_mem hc).2 (Icc_subset_Icc_right (g.time hc).2.le ht)]
  exact (g.first hc.1 (g.open_mem hc).2).closed_le ht

theorem duration_diff : DifferentiableAt ℝ (duration n m₀.τ) c :=
  (g.passage.2.2.2.1 _ (g.open_mem hc)).2.1.differentiableAt one_ne_zero

theorem path_diff : DifferentiableAt ℝ (starterMap p n e m₀) (par (m₀.τ c) c) :=
  (g.root.smooth _ (Ioo_subset_Icc_self (g.step hc)) _
    (g.track hc).label).differentiableAt one_ne_zero

theorem rate (v : W) : HasDerivAt (duration n m₀.τ ∘ centerLine c v) (rowSlope n m₀ c v) 0 := by
  have ht : HasFDerivAt (duration n m₀.τ) (fderiv ℝ (duration n m₀.τ) c) (centerLine c v 0) := by
    rw [centerLine_zero]; exact (g.duration_diff hc).hasFDerivAt
  exact ht.comp_hasDerivAt 0 (centerLine_deriv c v)

theorem move (v : W) : HasDerivAt (lastField p n e m₀ ∘ centerLine c v)
    (fderiv ℝ (starterMap p n e m₀) (par (m₀.τ c) c) (par (rowSlope n m₀ c v) v)) 0 := by
  have ht := par_ray (g.rate hc v) (centerLine_deriv c v)
  have hd : HasFDerivAt (starterMap p n e m₀)
      (fderiv ℝ (starterMap p n e m₀) (par (m₀.τ c) c))
      (par ((duration n m₀.τ ∘ centerLine c v) 0) (centerLine c v 0)) := by
    rw [Function.comp_apply,centerLine_zero,g.duration_eq hc]
    exact (g.path_diff hc).hasFDerivAt
  exact hd.comp_hasDerivAt 0 ht

theorem end_cont : ContinuousAt (lastField p n e m₀) c := by
  have ht : ContinuousAt (fun w => par (duration n m₀.τ w) w) c :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ W).symm.continuous.continuousAt.comp
      ((g.duration_diff hc).continuousAt.prodMk_nhds continuousAt_id)
  apply ContinuousAt.comp (f := fun w => par (duration n m₀.τ w) w) (g := starterMap p n e m₀) _ ht
  rw [g.duration_eq hc]
  exact (g.path_diff hc).continuousAt

end CenterChart

end FoldManifolds

