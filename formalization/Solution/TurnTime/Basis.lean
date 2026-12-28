module
public import Solution.TurnTime.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The canonical main differential at the undisturbed terminal time is split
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

theorem HeatFamily.terminal_basis (h : HeatFamily p l K b C M δ N e H S)
    (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀)
    (hn : J p e ≤ n) (hu : u ∈ ballN n p.r) (hl : low p e u = u)
    (ht : 1 ≤ (S.m e n).τ u) (h₀ : 20*e^9 ≤ e/32) :
    ∃ P, HeatBasis p n e (Real.exp (S.C₀/e)) (S.A e) (S.crit n) ((S.m e n).τ u) u P ∧
      Split P := by
  have hr := (h.data n).data.root.radius
  obtain ⟨_,_,_,_,hg⟩ := hp.local_graph
  obtain ⟨_,_,_,hf,_⟩ := hp.fixed e he
  have hv : u ∈ ballN n (2*p.r) := ⟨hu.1,by linarith [hu.2]⟩
  have hx : par ((S.m e n).τ u) u ∈ strip (horizon p e) (2*p.r) :=
    ⟨Ioo_subset_Icc_self ((hg e he n).1.time hu),hv.2⟩
  have hc : Cooled p n e (par ((S.m e n).τ u) u) := by
    refine ⟨hv,u,hv,fun _ _ _ => ?_⟩
    simp [high,hl]
  obtain ⟨hb,hi⟩ := h.control n (.finite (J_pos _ _) hn) _ _ hx ht hc
  rw [hl] at hb
  exact ⟨_,hb,hi.split_base ((hf.1 n).2 _ hx).2.1 (by linarith [hb.ep.2])⟩

end FoldManifolds

