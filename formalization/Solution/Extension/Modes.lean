module
public import Solution.Extension.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport of full Fourier compositions with equality on the physical interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}

abbrev viaReaction (p : Data) (R : Reaction) : Data := {p with R := R}

structure SameValues (p : Data) (R : Reaction) (e : ℝ) (w : E) : Prop where
  length : 0 < p.L
  fast : EqOn (atField p R.f e w) (atField p p.R.f e w) (spatial p)
  slow : EqOn (atField p R.g e w) (atField p p.R.g e w) (spatial p)
  smooth : ∀ s ∈ spatial p, let z := values p e w s
    (ContDiffAt ℝ ∞ R.f z ∧ ContDiffAt ℝ ∞ R.g z) ∧
    ContDiffAt ℝ ∞ p.R.f z ∧ ContDiffAt ℝ ∞ p.R.g z

theorem equal_modes (hL : 0 < p.L) (h : EqOn (atField p f e w) (atField p g e w) (spatial p)) :
    mode p f e w = mode p g e w := by
  funext j
  have hh : EqOn (fun s => atField p f e w s * basis p j s)
      (fun s => atField p g e w s * basis p j s) (uIcc (-p.L/2) (p.L/2)) := by
    rw [uIcc_of_le (by linarith)]
    exact fun _ hs => congrArg (· * _) (h hs)
  rw [mode,mode,intervalIntegral.integral_congr hh]

namespace SameValues
variable (h : SameValues p R e w)
include h
theorem symm : SameValues (viaReaction p R) p.R e w :=
  ⟨h.length,h.fast.symm,h.slow.symm,fun s hs => (h.smooth s hs).symm⟩

theorem modes : mode (viaReaction p R) R.f e w = mode p p.R.f e w ∧
    mode (viaReaction p R) R.g e w = mode p p.R.g e w :=
  ⟨equal_modes h.length h.fast,equal_modes h.length h.slow⟩

theorem regular_of (h₁ : Regular (viaReaction p R) e w) : Regular p e w := by
  refine ⟨by rw [← h.modes.1]; exact h₁.1,by rw [← h.modes.2]; exact h₁.2.1,
    fun j F hF => ?_,fun s hs => (h.smooth s hs).2⟩
  have hv : ∀ f g : Scalar, f ∈ ({R.f,R.g} : Set Scalar) →
      EqOn (atField p f e w) (atField p g e w) (spatial p) →
      IntervalIntegrable (fun s => atField p g e w s * basis p j s) volume (-p.L/2) (p.L/2) := by
    intro f g hf he
    refine IntervalIntegrable.congr (f := fun s => atField p f e w s * basis p j s)
      ?_ (h₁.2.2.1 j f hf)
    rw [uIoc_of_le (by linarith [h.length])]
    exact fun _ hs => congrArg (· * _) (he (Ioc_subset_Icc_self hs))
  rcases hF with rfl|hF
  · exact hv _ _ (Or.inl rfl) h.fast
  rw [mem_singleton_iff] at hF
  subst F
  exact hv _ _ (Or.inr rfl) h.slow

theorem regular : Regular (viaReaction p R) e w ↔ Regular p e w :=
  ⟨h.regular_of,h.symm.regular_of⟩

theorem fast_eq (n j : ℕ) : force (viaReaction p R) n e w j = force p n e w j :=
  if_congr Iff.rfl (congrFun h.modes.1 j) rfl

theorem slow_eq (n j : ℕ) : FoldManifolds.slow (viaReaction p R) n e w j =
    FoldManifolds.slow p n e w j :=
  if_congr Iff.rfl rfl (if_congr Iff.rfl (congrFun h.modes.2 j) rfl)

theorem source_eq (n : ℕ) (z : E) : source (viaReaction p R) n e w z ↔ source p n e w z := by
  unfold source
  simp only [h.regular,h.fast_eq,h.slow_eq]

end SameValues

theorem SameValues.elliptic (h : SameValues p R 0 w) (n : ℕ) :
    Elliptic (viaReaction p R) n w.fst w.snd ↔ Elliptic p n w.fst w.snd := by
  have hh : pt w.fst w.snd = w := pt_ext rfl rfl
  unfold Elliptic
  simp only [hh,h.regular,h.fast_eq]
  rfl

end FoldManifolds
