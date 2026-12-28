module
public import Solution.Regularity.Age
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation of infinite heat paths under a square summable envelope
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

theorem coordinate_slope (f : ℝ → X) (s t : ℝ) (j : ℕ) :
    slope f s t j = slope (fun t => f t j) s t := by
  simp only [slope_def_module,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply]

structure RowDerivative (f g : ℝ → X) (τ u : ℝ) (x : X) : Prop where
  cont : ContinuousOn f (Icc τ u)
  diff : ∀ t ∈ Ioo τ u, ∀ j, HasDerivAt (fun t => f t j) (g t j) t
  bound : ∀ t ∈ Ioo τ u, ∀ j, |g t j| ≤ x j

namespace RowDerivative
variable (h : RowDerivative f g τ u x)
include h

theorem slope_bound (hs : s ∈ Icc τ u) (ht : t ∈ Icc τ u) (hst : s < t) (j : ℕ) :
    |slope f s t j| ≤ x j := by
  have hd (z) (hz : z ∈ Ioo s t) := h.diff _ (Ioo_subset_Ioo hs.1 ht.2 hz) j
  have hc : ContinuousOn (fun z => f z j) (Icc s t) :=
    (coeffCL j).continuous.comp_continuousOn (h.cont.mono (Icc_subset_Icc hs.1 ht.2))
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (fun r => f r j) (fun r => g r j) hst hc hd
  rw [coordinate_slope,slope_def_field,← hz']
  exact h.bound _ (Ioo_subset_Ioo hs.1 ht.2 hz) j

theorem derivative (ht : t ∈ Ioo τ u) : HasDerivAt f (g t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_dominated_rows ?_ (h.bound t ht) (fun j => ?_)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with s hs hi j
    rcases lt_or_gt_of_ne (show s ≠ t from hs) with hst|hst
    · rw [slope_comm]
      exact h.slope_bound hi (Ioo_subset_Icc_self ht) hst j
    exact h.slope_bound (Ioo_subset_Icc_self ht) hi hst j
  · exact (h.diff t ht j).tendsto_slope.congr (fun _ => (coordinate_slope f _ _ j).symm)

theorem lip (hs : s ∈ Icc τ u) (ht : t ∈ Icc τ u) (hst : s ≤ t) :
    ‖f t-f s‖ ≤ (t-s)*‖x‖ := by
  rcases hst.eq_or_lt with he|he
  · simp [he]
  have hh := norm_le_of_coords (x := slope f s t) (y := x)
    (fun j => (h.slope_bound hs ht he j).trans (le_abs_self _))
  rw [slope_def_module,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sub_pos.mpr he)).le,
    inv_mul_le_iff₀ (sub_pos.mpr he)] at hh
  exact hh

end RowDerivative

def diffField (ν : ℕ → ℝ) (f g : ℝ → X) (t : ℝ) :=
  pack fun j => -ν j*f t j + g t j

namespace Diffusion
variable {ν : ℕ → ℝ} (h : Diffusion ν τ u f g)

theorem diff_apply (ht : t ∈ Icc τ u)
    (hb : ∀ t ∈ Icc τ u, ∀ j, |-ν j*f t j + g t j| ≤ x j) (j : ℕ) :
    diffField ν f g t j = -ν j*f t j+g t j :=
  pack_apply ((lp.memℓp x).mono' (fun j => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact (hb _ ht _).trans (le_abs_self _))) _

include h
theorem derivative (hb : ∀ t ∈ Icc τ u, ∀ j, |-ν j*f t j + g t j| ≤ x j) :
    RowDerivative f (diffField ν f g) τ u x ∧ ContinuousOn (diffField ν f g) (Icc τ u) := by
  have hh (t) (ht : t ∈ Icc τ u) (j : ℕ) : |diffField ν f g t j| ≤ x j := by
    rw [diff_apply ht hb]; exact hb _ ht j
  refine ⟨⟨h.cont,fun t ht j => ?_,fun _ ht => hh _ (Ioo_subset_Icc_self ht)⟩,?_⟩
  · rw [diff_apply (Ioo_subset_Icc_self ht) hb]; exact h.ode t ht j
  intro t ht
  refine tendsto_dominated_rows (eventually_mem_nhdsWithin.mono hh) (hh t ht) (fun j => ?_)
  rw [diff_apply ht hb]
  have h₁ := (coeffCL j).continuous.comp_continuousOn h.cont
  have h₂ := (coeffCL j).continuous.comp_continuousOn h.load
  refine (((h₁ _ ht).const_mul (-ν j)).add (h₂ _ ht)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (diff_apply hs hb j).symm

end Diffusion

end FoldManifolds
