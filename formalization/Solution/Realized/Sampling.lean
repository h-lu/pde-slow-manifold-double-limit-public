module
public import Solution.HeatMargin.Tests
public import Solution.Observed.Original
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Retaining the chosen charts and flight estimates for smooth reactions
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l : ℕ} {K C C₀ h b ρ B r r₀ E₀ : ℝ} {S : Family}
  {R G : Reaction} {κ : Set Reaction} {P₀ : Reaction → Data}

def Sampled (p : Data) (K r : ℝ) (S : Family) : Prop :=
  ∃ (q : PreparedModel p) (z : Corridor q) (j₀ : PathBounds z) (S' : Family) (E₀ : ℝ),
    q.K = K ∧ SmoothBox {p with r := r} q.l q.K q.b q.C ∧ FixedSelection q r S' ∧
    FixedPaired j₀ p.B r (S'.narrow E₀) ∧ S = hitFamily (S'.narrow E₀)

theorem FixedModel.smooth_reaction (u : FixedModel p K) (h : FlatPair p.R) :
    viaReaction p u.R = p := by
  obtain ⟨hf,ν,hν,_,hg⟩ := h
  have ha := u.common.extension.fast_fix (by rw [hf]; unfold quadratic; dsimp only; fun_prop)
  have hb := u.common.extension.slow_fix (by rw [funext hg]; fun_prop)
  have he : u.R = p.R := by
    have hi (a b : Reaction) (hx : a.f = b.f) (hy : a.g = b.g) : a = b := by
      cases a; cases b; congr
    exact hi _ _ ha hb
  rw [he]

theorem FixedModel.sample (u : FixedModel p K) {z : Corridor u.model} {j₀ : PathBounds z}
    (hx : SmoothBox {viaReaction p u.R with r := r} u.model.l u.model.K u.model.b u.model.C)
    (hf : FixedSelection u.model r S) (hh : FixedPaired j₀ p.B r (S.narrow E₀))
    (h : FlatPair p.R) : Sampled p K r (hitFamily (S.narrow E₀)) := by
  have hi : Sampled (viaReaction p u.R) K r (hitFamily (S.narrow E₀)) :=
    ⟨u.model,z,j₀,S,E₀,u.algebra,hx,hf,hh,rfl⟩
  rwa [u.smooth_reaction h] at hi

end FoldManifolds
