module
public import Solution.Extension.Mollifier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth localization of all finite orders on the given compact set
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

namespace Extension

variable {n m : ℕ} {ε δ : ℝ} {K : Set BoxPoint} {f g : Scalar}

theorem cutoff {U : Set BoxPoint} (hK : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ g : Scalar, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x, g x ∈ Icc 0 1) ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨r,hr,he⟩ := hK.exists_cthickening_subset_open hu hku
  obtain ⟨δ,hδ,hd⟩ := hK.exists_cthickening_subset_open isOpen_thickening
    (self_subset_thickening hr K)
  obtain ⟨a,ha,h₁,h₂⟩ := (isOpen_thickening (δ := r) (E := K)).exists_contDiff_support_eq
    (n := ⊤)
  obtain ⟨b,hb,h₃,h₄⟩ := (isClosed_cthickening (δ := δ) (E := K)).isOpen_compl.exists_contDiff_support_eq
    (n := ⊤)
  have ha₀ (x) : 0 ≤ a x := (h₂ (mem_range_self x)).1
  have hb₀ (x) : 0 ≤ b x := (h₄ (mem_range_self x)).1
  have hp (x) : 0 < a x + b x := by
    by_cases hx : x ∈ cthickening δ K
    · have h : x ∈ Function.support a := ha.symm ▸ hd hx
      exact add_pos_of_pos_of_nonneg ((ha₀ x).lt_of_ne (Ne.symm h)) (hb₀ x)
    · have h : x ∈ Function.support b := by rw [hb]; exact hx
      exact add_pos_of_nonneg_of_pos (ha₀ x) ((hb₀ x).lt_of_ne (Ne.symm h))
  let g := fun x => a x / (a x + b x)
  have hs : tsupport g ⊆ cthickening r K := by
    refine closure_minimal (Subset.trans ?_ (thickening_subset_cthickening r K))
      isClosed_cthickening
    rw [← ha]
    intro x hx
    exact fun h => hx (by simp [g,h])
  refine ⟨g,h₁.div (h₁.add h₃) (fun x => (hp x).ne'),
    hK.cthickening.of_isClosed_subset isClosed_closure hs,hs.trans he,
    fun x => ⟨div_nonneg (ha₀ x) (hp x).le,
      (div_le_one (hp x)).mpr (le_add_of_nonneg_right (hb₀ x))⟩,?_⟩
  intro x hx
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)] with y hy
  have h : y ∉ Function.support b := by
    rw [hb]
    exact fun hn => hn (thickening_subset_cthickening δ K hy)
  have hy₀ : b y = 0 := not_ne_iff.mp h
  exact (div_eq_one_iff_eq (hp y).ne').mpr (by rw [hy₀,add_zero])

theorem finite_extension (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ g : Scalar, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U := {x | ContDiffAt ℝ n f x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ n f x from hx).eventually (by simp)
  obtain ⟨g,hd,hc,hs,_,he⟩ := cutoff hK ho fun x hx => (hf x hx).of_le (m := n) (by simp)
  refine ⟨g * f,contDiff_iff_contDiffAt.mpr ?_,hc.mul_right,fun x hx => ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport g
    · exact ((contDiff_infty.mp hd n).contDiffAt).mul (hs hx)
    · apply (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · filter_upwards [he x hx] with y hy
    simp [hy]

end Extension

end FoldManifolds
