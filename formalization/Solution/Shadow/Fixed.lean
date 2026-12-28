module
public import Solution.Shadow.System
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solving the mixed boundary problem on the original closed time interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {D : ℝ → X × X → X × X} {I : X → X}

namespace ShadowData
variable (q : ShadowData p e a L N α T R D I) {u v : ShadowPath T}
include q

theorem contraction (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖q.update u-q.update v‖ ≤ shadowRatio L a * ‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg q.factor.1 (norm_nonneg _))).mpr
  intro t
  rw [ContinuousMap.sub_apply,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  have hr := q.input_bound hu hv
  have hN := mul_nonneg (show 0 ≤ L-6*a by linarith [q.scale,q.fast]) (norm_nonneg (u-v))
  have hd := driven_bound q.margin q.rate (q.signal_cont u).fst (q.signal_cont v).fst
    hN (fun _ ht => (q.side_bound hu hv ht).1) t.property (q.input u) (q.input v)
  exact max_le (hd.trans ((add_le_add hr le_rfl).trans (q.fast_gain (norm_nonneg _))))
    ((q.slow_bound hu hv t).trans
      (mul_le_mul_of_nonneg_right (q.small.trans q.half) (norm_nonneg _)))

theorem signal_zero : q.signal 0 = 0 := by
  ext1 t
  exact q.zero _ (q.clockAt t).property

theorem basis (t : Icc (0:ℝ) T) :
    (q.update 0 t).2 = 0 ∧ ‖(q.update 0 t).1‖ ≤ ‖I 0‖ := by
  have he (s) (hs : s ∈ Icc 0 T) : q.signal 0 s = 0 := by rw [q.signal_zero]; rfl
  have hs : (q.update 0 t).2 = 0 := by
    apply eq_of_coords
    intro j
    change green _ _ _ (fun s => (q.signal 0 s).2) _ _ = _
    rw [green_apply _ t.property (q.signal_cont 0).snd]
    exact response_zero t.property (edge_mem q.nonempty _) (fun s h => by dsimp only; rw [he s h]; rfl) _
  refine ⟨hs,?_⟩
  have h := (driven_diffusion (fun j => q.margin.le.trans (q.rate j)) q.nonempty
    (q.input 0) (q.signal_cont 0).fst).estimate q.margin q.rate
      (B := 0) le_rfl (fun s h => by rw [he s h]; exact norm_zero.le) t.property
  rw [driven_initial (fun j => q.margin.le.trans (q.rate j)) q.nonempty _ (q.signal_cont 0).fst,
    zero_div,add_zero] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr q.margin.le) (sub_nonneg.mpr t.property.1))))

theorem fixed (hI : ‖I 0‖ ≤ a/L*R) :
    ∃ u, q.update u = u ∧ ‖u‖ ≤ R ∧ ‖u‖ ≤ L/a*‖I 0‖ ∧
      ∀ t, ‖(u t).2‖ ≤ shadowFactor p a N * Real.sqrt e * ‖u‖ := by
  have h₁ : ‖q.update 0‖ ≤ ‖I 0‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    rw [Prod.norm_def,(q.basis t).1,norm_zero]
    exact max_le (q.basis t).2 (norm_nonneg _)
  obtain ⟨x,hx,hx',hb⟩ := contraction_ball q.radius.le q.factor h₁
    (by simpa only [shadowRatio,sub_sub_cancel] using hI) (fun _ hu _ hv => q.contraction hu hv)
  rw [shadowRatio,sub_sub_cancel,div_eq_inv_mul,inv_div] at hb
  refine ⟨x,hx,hx',hb,fun t => ?_⟩
  have hi := q.slow_bound hx' (show ‖(0:ShadowPath T)‖ ≤ R by simpa using q.radius.le) t
  rwa [hx,(q.basis t).1,sub_zero,sub_zero] at hi

end ShadowData

end FoldManifolds
