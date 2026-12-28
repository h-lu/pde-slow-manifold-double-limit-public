module
public import Solution.Inlet.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Point witnesses and transfer of intrinsic separation to finite ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem norm_obs_mono (p : Data) (hs : s ≤ t) (ht : t ≤ p.h) (w : E) :
    ‖obs p s w‖ ≤ ‖obs p t w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2 (obs p t w)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_lower_mono p hs ht w.fst) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lower_mono p hs ht w.snd) _)

def IntrinsicWitness (p : Data) (S : Family) (c e : ℝ) :=
  ∃ w ∈ reached p pde (S.m e pde), ∀ w' ∈ singularSet p pde (S.crit pde),
    c*delay p e ≤ ‖obs p (-p.h) (w-w')‖

def TopWitness (p : Data) (S : Family) (c e : ℝ) :=
  ∃ w ∈ manifold p pde (S.m e pde), ∀ w' ∈ singularSet p pde (S.crit pde), c ≤ ‖w-w'‖

structure SeparatedFamily (p : Data) (K : ℝ) (S : Family) (c₁ c₂ : ℝ) : Prop where
  charts : PassageFamily p K S
  bpos : 0 < p.b
  radius : 0 < p.r
  price : 0 < c₁
  top : 0 < c₂
  intrinsic : ∀ e ∈ Ioc 0 S.ε₀, IntrinsicWitness p S c₁ e
  strong : ∀ e ∈ Ioc 0 S.ε₀, TopWitness p S c₂ e

namespace SeparatedFamily
variable (h : SeparatedFamily p K S c₁ c₂)
include h

theorem points_healthy (he : e ∈ Ioc 0 S.ε₀) (i : Comparison) (n : ℕ) :
    healthy (points p n (S.m e n) i) := by
  obtain ⟨h₁,h₂⟩ := h.charts.bounded h.radius he n
  cases i
  · exact h₁
  · exact h₂
  · exact h₂

theorem strong_gap (he : e ∈ Ioc 0 S.ε₀) :
    c₂ ≤ totalError p S p.h e pde .whole := by
  obtain ⟨w,hw,hh⟩ := h.strong _ he
  rw [totalError_points _ _ _ _ _ (by intro h; cases h),points,hd_comm]
  refine hd_lower le_rfl (h.charts.selection.1.healthy h.bpos h.radius pde)
    (h.charts.bounded h.radius he pde).1 hw (fun x hx => ?_)
  rw [strong_observation,strong_observation,norm_sub_rev]
  exact hh _ hx

theorem separation (he : e ∈ Ioc 0 S.ε₀) (hs : s ∈ Icc (-p.h) p.h) (i : Comparison) :
    c₁*delay p e ≤ totalError p S s e pde i := by
  have hx := h.charts.selection.1.healthy h.bpos h.radius pde
  have hr := h.charts.bounded h.radius he pde
  obtain ⟨w,hw,hh⟩ := h.intrinsic _ he
  have hl (v) (hv : v ∈ singularSet p pde (S.crit pde)) :
      c₁*delay p e ≤ ‖obs p s v-obs p s w‖ := by
    rw [norm_sub_rev,← obs_sub p hs.2]
    exact (hh v hv).trans (norm_obs_mono _ hs.1 hs.2 _)
  have hb := hd_lower hs.2 hx hr.2 hw hl
  rw [hd_comm] at hb
  cases i with
  | fromEntry => exact hb
  | arcs => exact hb.trans (hd_le_matched hs.2 hr.2 hx)
  | whole =>
    obtain ⟨_,hm⟩ := h.charts.local_passage he pde
    rw [totalError_points _ _ _ _ _ (by intro h; cases h),points,hd_comm]
    exact hd_lower hs.2 hx hr.1 (hm.2.2.1 hw) hl

theorem transfer (he : e ∈ Ioc 0 S.ε₀) (hs : s ∈ Icc (-p.h) p.h)
    (m : UpperComparison p S s c C) (hn : 0 < n) (i : Comparison) :
    c₁*delay p e ≤ C*rankRate p s n + totalError p S s e n i := by
  have h₀ (j : Comparison) (hj : j ≠ .arcs) :
      c₁*delay p e ≤ C*rankRate p s n + totalError p S s e n j := by
    have hu := h.separation he hs j
    have hv := (m.rank _ he _ hn j).2.1
    rw [totalError_points _ _ _ _ _ hj] at hu ⊢
    rw [rankError_points _ _ _ _ _ hj,hd_comm] at hv
    exact hu.trans ((hd_triangle hs.2 (h.points_healthy he j pde) (h.points_healthy he j n) _).trans
      (add_le_add hv le_rfl))
  cases i with
  | whole => exact h₀ _ (by intro h; cases h)
  | fromEntry => exact h₀ _ (by intro h; cases h)
  | arcs => exact (h₀ .fromEntry (by intro h; cases h)).trans (add_le_add le_rfl (m.reached _ he n))

end SeparatedFamily

end FoldManifolds
