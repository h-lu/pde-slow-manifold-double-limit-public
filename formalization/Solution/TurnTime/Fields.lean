module
public import Solution.BaseFoot.Nominal
public import Solution.Point.Reach
public import Solution.HeatMargin.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The low reference trajectory and the launched trajectory at a late common time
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

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

theorem HeatFamily.end_fields (h : HeatFamily p l K b C M δ N e H S)
    (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀)
    (hr : HighRank p (d*2) U) (hρ : 0 < p.ρ) (hq : LabelControl p m e (S.m e m))
    (hf : FootMatch p S n m d e a P u u₀ w₀)
    (ht : t ∈ Icc 0 (horizon p e)) (hl : 4*c/e ≤ t) :
    ‖entranceOrbit (S.m e n) u t - launchPath m (S.m e m) w₀ t‖ ≤
      lateDistance p l b C M N e (U e) c (1/(n:ℝ)^d+‖u-foot p S e m w₀‖) := by
  have g := (h.data n).data
  have hi := hp.to_low g.force g.root.radius hρ he g.launch.small hq hf.mem ht hl
  have hh := (h.edges hf.base hf.rank hr hf.room (observation_mem g.force.order g.force.entry he.1 ht)).1
  obtain ⟨_,_,_,_,hg⟩ := hp.local_graph
  obtain ⟨_,_,hx⟩ := hp.selection.2.2
  have hu : u ∈ ballN n p.r := ⟨clip_low hf.base.ge hf.base.low,hf.base.left⟩
  have hv : u ∈ ballN n (2*p.r) := ⟨hu.1,by linarith [hu.2,g.root.radius]⟩
  have hw := ((hx e he).2 n).2.active_value g.force g.launch.small hv ht
  rw [hf.base.low] at hw
  rw [((hg e he n).1.at_low hu hf.base.low).1 ht,fixedPath,hw]
  have h₁ := norm_sub_le_of_le (show ‖meanPath p e t + rootPath p n e (S.A e) (S.crit n) u t -
    (meanPath p e t + rootPath p m e (S.A e) (S.crit m) (foot p S e m w₀) t)‖ ≤
      sameCost p l b C M N e (U e)*(1/(n:ℝ)^d+‖u-foot p S e m w₀‖) by
      rw [add_sub_add_left_eq_sub]; exact hh) hi
  rw [sub_sub_sub_cancel_right] at h₁
  unfold lateDistance
  linarith only [h₁,mul_nonneg (show 0 ≤ cooling p e c from (Real.exp_pos _).le) g.root.radius.le]

end FoldManifolds

