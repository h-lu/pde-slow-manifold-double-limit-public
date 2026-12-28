module
public import Solution.Frozen.Velocity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform derivative estimates for scalar multiplication and composition along a graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

variable {u : V → ℝ} {v : V → Y} {R : ℝ}

namespace JetBounds

theorem compact (hs : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ k v x) :
    ∃ C, JetBounds S k C v := by
  have he (i : ℕ) (hi : i ≤ k) : ∃ B, ∀ x ∈ S, ‖iteratedFDeriv ℝ i v x‖ ≤ B := by
    have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ i v x‖) S :=
      fun x hx => ((h x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hi)).norm.continuousWithinAt
    obtain ⟨B,hB⟩ := hs.bddAbove_image hc
    exact ⟨B,fun _ hx => hB (mem_image_of_mem _ hx)⟩
  choose! B hB using he
  obtain ⟨C,hC⟩ := ((finite_Iic k).image B).bddAbove
  exact ⟨max 0 C,le_max_left _ _,h,fun x hx i hi => (hB i hi x hx).trans
    ((hC (mem_image_of_mem _ (mem_Iic.mpr hi))).trans (le_max_right _ _))⟩

theorem congr (h : JetBounds S k M v) {w : V → Y} (ho : IsOpen S) (he : EqOn v w S) :
    JetBounds S k M w := by
  have hh (x) (hx : x ∈ S) : w =ᶠ[𝓝 x] v := by
    filter_upwards [ho.mem_nhds hx] with y hy using (he hy).symm
  refine ⟨h.nn,fun x hx => (h.smooth _ hx).congr_of_eventuallyEq (hh x hx),fun x hx i hi => ?_⟩
  rw [((hh x hx).iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  exact h.bound _ hx i hi

theorem smul (hu : JetBounds S k M u) (hv : JetBounds S k N v) (ho : IsOpen S) :
    JetBounds S k (2^k*M*N) (fun x => u x • v x) := by
  have hm := hu.nn
  have hn := hv.nn
  have h (x) (hx : x ∈ S) : ContDiffAt ℝ k (fun y => u y • v y) x := (hu.smooth x hx).smul (hv.smooth x hx)
  have hf : ContDiffOn ℝ k u S := fun x hx => (hu.smooth _ hx).contDiffWithinAt
  have hg : ContDiffOn ℝ k v S := fun x hx => (hv.smooth _ hx).contDiffWithinAt
  have hs := ho.uniqueDiffOn (𝕜 := ℝ)
  refine ⟨by positivity,h,fun x hx m hmk => ?_⟩
  have he : (m:ℕ∞ω) ≤ k := by exact_mod_cast hmk
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs ((h x hx).of_le he) hx]
  refine (norm_iteratedFDerivWithin_smul_le hf hg hs hx he).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*M*N := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hmk
      have hj : m-i ≤ k := (Nat.sub_le _ _).trans hmk
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hu.smooth x hx).of_le
          (by exact_mod_cast hi')) hx,
        iteratedFDerivWithin_eq_iteratedFDeriv hs ((hv.smooth x hx).of_le
          (by exact_mod_cast hj)) hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu.bound _ hx i hi') (by positivity))
        (hv.bound _ hx _ hj) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
        Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hmk) hm) hn

theorem pair {w : V → Z} (hv : JetBounds S k M v) (hw : JetBounds S k N w) :
    JetBounds S k (‖ContinuousLinearMap.inl ℝ Y Z‖*M + ‖ContinuousLinearMap.inr ℝ Y Z‖*N)
      (fun x => (v x,w x)) := by
  have h := (hv.map (ContinuousLinearMap.inl ℝ Y Z)).add (hw.map (ContinuousLinearMap.inr ℝ Y Z))
  convert h using 1
  funext x
  simp

end JetBounds

end FoldManifolds
