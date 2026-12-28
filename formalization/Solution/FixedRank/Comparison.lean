module
public import Solution.FixedRank.Starting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two prefix comparison powers with a common retained label
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t K b C M H N δ R : ℝ} {l n j : ℕ}
  {r : ι → ℕ} {κ : ℕ → Critical} {v w : ι → W} {z a : W} {k : Critical} {A : ℝ → ℝ}
  {S : Family}
variable {f : Frame} {F : ℕ → D → Path} {x y : D} {u X₀ : ι → D} {T : ℕ → ℕ → D → Path}
variable {D₀ : ℝ}


theorem lifted_active (S : Family) (e : ℝ) (hx : clip n x.snd = x.snd) :
    lifted S e n x = (S.m e n).ψ x := by
  rw [lifted,lift,base_formula,Function.comp_apply,active_fixed hx,hx,sub_self,ext_zero,
    show pt 0 0 = 0 from rfl,add_zero]

namespace BandRank
variable (q : BandRank p l K b C M e H N δ R S T)
  (h : ∀ n, BandPlan p l n K b C M e H N D₀ S)
include q h

variable {E₀ E₁ : ℝ}
  (hE : 0 ≤ E₀) (hr : 2*E₀ ≤ E₁)
  (hf : ∀ n, 0 < n → ∀ m ≥ n, PrefixCost p n e E₀ (S.m e n) (S.m e m))
include hE hr hf

omit hE in
theorem tested_comparison (n : ℕ) : PrefixComparison p S n e E₁ := by
  intro hn x hx i hi
  have hn' := (J_pos p e).trans_le hn
  have hv := (q.chart_limit h (x := x) ⟨hx.1,hx.2.2⟩).1
  rw [lifted_active S e (clip_pde _)] at hv
  have hv' := (((obs_continuous hi.2).tendsto _).comp (hv.const_sub ((S.m e n).ψ x))).norm
  constructor
  · refine (le_of_tendsto hv' ?_).trans (mul_le_mul_of_nonneg_right hr (by positivity))
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Function.comp_apply,lifted_active S e ((Subrank.finite hn' hm).ball hx.2).1]
    exact ((hf n hn' m hm).2.2 hn x hx i hi).1
  intro k hk hm hs
  refine (le_of_tendsto hv' ?_).trans (mul_le_mul_of_nonneg_right hr (by positivity))
  filter_upwards [eventually_ge_atTop n] with m hm'
  rw [Function.comp_apply,lifted_active S e ((Subrank.finite hn' hm').ball hx.2).1]
  exact ((hf n hn' m hm').2.2 hn x hx i hi).2 k hk hm hs

end BandRank

end FoldManifolds

