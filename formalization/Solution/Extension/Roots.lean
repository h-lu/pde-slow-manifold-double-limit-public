module
public import Solution.Extension.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of root uniqueness at the entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀) (hs : SectionBox p A V L b)
include h

theorem left_margin (he : ∀ x ∈ leftEdge p, 0 < R.f x) (C : ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ u ∈ leftInterval p, e*C < R.f (u,p.b,e) := by
  have ho : IsOpen {x : ℝ × ℝ | x.2*C < R.f (x.1,p.b,x.2)} :=
    isOpen_lt (continuous_snd.mul continuous_const)
      (h.fast.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  obtain ⟨U,W,_,hw,hu,h₀,ht⟩ := generalized_tube_lemma
    (show IsCompact (leftInterval p) from isCompact_Icc) (isCompact_singleton (x := (0:ℝ))) ho
    (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change y = 0 at hy
      subst y
      simpa using he (x,p.b,0) ⟨hx,rfl,rfl⟩)
  filter_upwards [hw.mem_nhds (h₀ (mem_singleton _))] with e he u h'
  exact ht (show (u,e) ∈ U ×ˢ W from ⟨hu h',he⟩)

include hr

theorem small_axis (hu : |u| ≤ p.d) (he : e ∈ Icc 0 E₀) :
    R.f (u,p.b,e) = p.R.f (u,p.b,e) := by
  rcases he.1.eq_or_lt with h₀|h₀
  · subst e
    exact (h.cut _ (hr.at_zero fun _ he => hr.horizontal he hu)).1
  exact (h.cut _ (hr.horizontal ⟨h₀,he.2⟩ hu)).1

theorem no_extra (C : ℝ) :
    ∀ᶠ e in 𝓝[≥] (0:ℝ), ∀ u ∈ rootWindow p,
      R.f (u,p.b,e) = e*C → p.R.f (u,p.b,e) = e*C := by
  rcases h.roots with he|he|he
  · rw [he]
    exact Eventually.of_forall fun _ _ _ h => h
  · filter_upwards [Icc_mem_nhdsGE hr.time.1] with e he' u hu hx
    have h₀ : (u,p.b,e) ∈ cutRange p E₀ := by
      rcases he'.1.eq_or_lt with h₀|h₀
      · subst e; exact hr.at_zero (he u hu)
      exact he u hu e ⟨h₀,he'.2⟩
    exact (h.cut _ h₀).1.symm.trans hx
  filter_upwards [Icc_mem_nhdsGE hr.time.1,(h.left_margin he C).filter_mono nhdsWithin_le_nhds]
    with e he' hm u hu hx
  rcases le_total u (-p.d) with ha|ha
  · exact ((hm u ⟨hu.1.le,ha⟩).ne hx.symm).elim
  have h₀ := Real.sqrt_pos.mpr hr.entry
  have hv : |u| ≤ p.d := abs_le.mpr ⟨ha,by linarith [hu.2,hr.radius]⟩
  exact (h.small_axis hr hv he').symm.trans hx

include hs

theorem root :
    ∃! u, u ∈ rootWindow p ∧ R.f (u,p.b,0) = 0 := by
  have h₀ := hs.sections.base
  have hu : |ub p| ≤ p.d := (le_max_left _ _).trans hs.sections.2.2.1.le
  refine ⟨ub p,⟨h₀.1,(h.small_axis hr hu ⟨le_rfl,hr.time.1.le⟩).trans h₀.2⟩,fun u hu => ?_⟩
  exact hs.sections.2.2.2.1.unique ⟨hu.1,by
    simpa using (h.no_extra hr 0).self_of_nhdsWithin (le_refl 0) u hu.1 (by simpa using hu.2)⟩ h₀

theorem base : ub {p with R := R} = ub p := by
  have h₀ := hs.sections.base
  have hu : |ub p| ≤ p.d := (le_max_left _ _).trans hs.sections.2.2.1.le
  exact (h.root hr hs).unique (Classical.epsilon_spec (h.root hr hs).exists)
    ⟨h₀.1,(h.small_axis hr hu ⟨le_rfl,hr.time.1.le⟩).trans h₀.2⟩

end RangeExtension

end FoldManifolds

