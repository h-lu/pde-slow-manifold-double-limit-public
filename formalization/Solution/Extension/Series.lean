module
public import Solution.Extension.Truncate
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extension of a smooth restriction by telescoping finite order localizations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

namespace Extension

variable {n m : ℕ} {ε δ : ℝ} {K : Set BoxPoint} {f g : Scalar}

def tol (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem tol_summable : Summable tol :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem summable_error {a : ℕ → Scalar}
    (h : ∀ n, ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (a n) x‖ ≤ tol n) (x : BoxPoint) :
    Summable (fun n => a n x) :=
  tol_summable.of_norm_bounded fun n => by simpa only [norm_iteratedFDeriv_zero] using h n 0 (Nat.zero_le _) x

theorem smooth_tail {a : ℕ → Scalar} (ha : ∀ n : ℕ, ContDiff ℝ n (a n))
    (h : ∀ n, ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (a n) x‖ ≤ tol n) (m : ℕ) :
    ContDiff ℝ m (fun x => ∑' n, a (n+m) x) := by
  have hl (i : ℕ) : m ≤ i+m := Nat.le_add_left _ _
  exact contDiff_tsum (N := m) (f := fun n => a (n+m)) (v := fun _ n => tol (n+m))
    (fun n => (ha _).of_le (by exact_mod_cast hl n))
    (fun _ _ => (summable_nat_add_iff m).mpr tol_summable) (fun k i x hk =>
      h _ k ((show k ≤ m by exact_mod_cast hk).trans (hl i)) x)

/-- The first m localized differences telescope to the m-th localization and a
finite smooth correction. The remaining series converges in the Cᵐ norm. -/
theorem smooth_on_compact (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ g : Scalar, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  choose u hu hc he using finite_extension hK hf
  let d : ℕ → Scalar := fun n => u n - u (n+1)
  have hd (n : ℕ) : ContDiff ℝ n (d n) :=
    (hu n).sub ((hu (n+1)).of_le (by exact_mod_cast Nat.le_succ n))
  have hz (n : ℕ) : ∀ x ∈ K, d n =ᶠ[𝓝 x] 0 := by
    intro x hx
    filter_upwards [he n x hx,he (n+1) x hx] with y h₁ h₂
    simp [d,h₁,h₂]
  choose v hv hv₀ hv₁ using fun n => smooth_error ((hc n).sub (hc (n+1)))
    (hd n) hK (hz n) (show 0 < tol n by unfold tol; positivity)
  let a : ℕ → Scalar := fun n => v n - d n
  have ha (n : ℕ) : ContDiff ℝ n (a n) := (contDiff_infty.mp (hv n) _).sub (hd n)
  refine ⟨fun x => u 0 x + ∑' n, a n x,contDiff_infty.mpr ?_,fun x hx => ?_⟩
  · intro m
    have eq : (fun x => u 0 x + ∑' n, a n x) = fun x =>
        (u m x + ∑ i ∈ Finset.range m, v i x) + ∑' n, a (n+m) x := by
      funext x
      rw [← (summable_error (a := a) hv₁ x).sum_add_tsum_nat_add m]
      simp only [a,d,Pi.sub_apply]
      rw [Finset.sum_sub_distrib,Finset.sum_range_sub' (fun i => u i x)]
      ring
    rw [eq]
    exact ((hu m).add (ContDiff.sum (f := v) fun i _ => contDiff_infty.mp (hv i) m)).add
      (smooth_tail ha hv₁ m)
  · have hz' (n) : a n x = 0 := by
      simp [a,(hv₀ n x hx).eq_of_nhds,(hz n x hx).eq_of_nhds]
    simp [hz',(he 0 x hx).eq_of_nhds]

end Extension

end FoldManifolds
