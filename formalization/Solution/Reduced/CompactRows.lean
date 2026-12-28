module
public import Solution.Reduced.Envelope
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common subsequence on every Fourier coordinate of a heat path
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {x : X} {u t s M : ℝ} {v F : ℝ → X}

def rowCost (p : Data) (x : X) (M : ℝ) (j : ℕ) :=
  μ p j*|heatEnvelope p x M j| + M

namespace HeatPath
variable (h : HeatPath p x M u v F)
include h

theorem row_cont (j : ℕ) : ContinuousOn (fun t => v t j) (Icc 0 u) :=
  (coeffCL j).continuous.comp_continuousOn h.cont

theorem row_diff_order (hL : 0 < p.L) (hs : s ∈ Icc 0 u) (ht : t ∈ Icc 0 u)
    (hst : s ≤ t) (j : ℕ) :
    |v t j - v s j| ≤ rowCost p x M j * |t-s| := by
  rcases hst.eq_or_lt with rfl|hlt
  · simp
  let g := fun r => -μ p j*v r j + F r j
  have hi : Icc s t ⊆ Icc 0 u := Icc_subset_Icc hs.1 ht.2
  have ho : Ioo s t ⊆ Ioo 0 u := Ioo_subset_Ioo hs.1 ht.2
  obtain ⟨r,hr,hh⟩ := exists_hasDerivAt_eq_slope (fun r => v r j) g hlt
    ((h.row_cont j).mono hi) (fun _ hr => (h.heat j).ode
      ((coeffCL j).continuous.comp_continuousOn h.load) (ho hr))
  rw [← (eq_div_iff (sub_pos.mpr hlt).ne').mp hh,abs_mul]
  have hr' := hi (Ioo_subset_Icc_self hr)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold g rowCost
  refine (abs_add_le _ _).trans (add_le_add ?_ ((coord_le _ _).trans (h.bound _ hr')))
  rw [abs_mul,abs_neg,abs_of_nonneg (μ_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left ((h.envelope hL hr' _).trans (le_abs_self _)) (μ_nonneg _ _)

theorem row_diff (hL : 0 < p.L) (hs : s ∈ Icc 0 u) (ht : t ∈ Icc 0 u) (j : ℕ) :
    dist (v t j) (v s j) ≤ rowCost p x M j * dist t s := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total s t with hst|hst
  · exact h.row_diff_order hL hs ht hst j
  · rw [abs_sub_comm,abs_sub_comm t]; exact h.row_diff_order hL ht hs hst j

end HeatPath

abbrev ScalarRow (u : ℝ) := BoundedContinuousFunction (↥(Icc 0 u)) ℝ

def HeatPath.row (h : HeatPath p x M u v F) (j : ℕ) : ScalarRow u :=
  BoundedContinuousFunction.mkOfCompact ⟨_,continuousOn_iff_continuous_domRestrict.mp (h.row_cont j)⟩

variable {V G : ℕ → ℝ → X}

theorem compact_heat_rows (hL : 0 < p.L) (h : ∀ i, HeatPath p x M u (V i) (G i)) (j : ℕ) :
    IsCompact (closure (range (fun i => (h i).row j))) := by
  let b := heatEnvelope p x M j
  let A := range (fun i => (h i).row j)
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-b) b) isCompact_Icc A ?_ ?_
  · rintro _ t ⟨i,rfl⟩
    exact abs_le.mp ((h i).envelope hL t.property j)
  · intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let L := |rowCost p x M j|+1
    have hp : 0 < L := by unfold L; positivity
    refine ⟨ε/L,div_pos hε hp,fun s hs => ?_⟩
    rintro ⟨_,i,rfl⟩
    have he := (lt_div_iff₀ hp).mp hs
    rw [dist_comm s t,mul_comm] at he
    exact ((h i).row_diff hL s.property t.property j).trans_lt ((mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg).trans_lt he)

theorem heat_subseq (hL : 0 < p.L) (h : ∀ i, HeatPath p x M u (V i) (G i)) :
    ∃ R : ℕ → ScalarRow u, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, Tendsto (fun i => (h (φ i)).row j) atTop (𝓝 (R j)) := by
  obtain ⟨R,_,φ,hφ,ht⟩ := (isCompact_univ_pi (compact_heat_rows hL h)).tendsto_subseq
    (x := fun i j => (h i).row j) (fun i j _ => subset_closure (mem_range_self i))
  exact ⟨R,φ,hφ,tendsto_pi_nhds.mp ht⟩


end FoldManifolds
