module
public import Solution.FixedRank.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing the tested tail inequalities to the limit without charging early velocities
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


namespace BandRank
variable (q : BandRank p l K b C M e H N δ R S T)
  (h : ∀ n, BandPlan p l n K b C M e H N D₀ S)
include q h

variable {E₀ E₁ : ℝ}
  (hE : 0 ≤ E₀) (hr : 2*E₀ ≤ E₁)
  (hf : ∀ n, 0 < n → ∀ m ≥ n, PrefixCost p n e E₀ (S.m e n) (S.m e m))
include hE hr hf

theorem tested_tail (n : ℕ) : TailBounds p n e E₁ (S.m e n) := by
  have hb : E₀ ≤ E₁ := by linarith
  intro x hx j hj g A₀ D₁
  have hj' := (J_pos p e).trans_le hj
  have hd : E₀ * (j:ℝ)^(-deltaH p) * Real.log (2*j) ≤ D₁ := by
    unfold D₁
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (logLoss_pos p hj').le
  have hv (i : ℝ) : E₀ * (j:ℝ)^(i-p.h-deltaH p) * ‖high p e x.snd‖ ≤
      E₁ * (j:ℝ)^(i-p.h-deltaH p) * ‖high p e x.snd‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (norm_nonneg _)
  rcases n.eq_zero_or_pos with rfl|hn
  · have hy : x ∈ strip (horizon p e) (2*p.r) := ⟨hx.1,hx.2.2⟩
    have hm := jetDomain_mem q.force.order q.force.entry q.chain.parameter.1 hy
    obtain ⟨h₁,h₂⟩ := q.remainder_limit h hy hj
    have he (n : ℕ) (hn : 0 < n) := (hf n hn n le_rfl).1.ambient hE hy hj
    have ht (u : D) : Tendsto (fun n => fderiv ℝ (rankTail p e S j n) x u)
        atTop (𝓝 (A₀ u)) :=
      (show Continuous (fun F : D →L[ℝ] E => F u) from continuous_id'.clm_apply
        continuous_const).continuousAt.tendsto.comp h₂
    refine ⟨(h pde).remainder_smooth hm j,fun hu => ?_,fun i hi => ⟨?_,fun v => ?_⟩⟩
    · refine (le_of_tendsto (ht (par 1 0)).norm ?_).trans hd
      filter_upwards [eventually_gt_atTop 0] with n hn using (he n hn).1 hu
    · refine (le_of_tendsto (((obs_continuous hi.2).tendsto _).comp h₁).norm ?_).trans (hv i)
      filter_upwards [eventually_gt_atTop 0] with n hn using ((he n hn).2 i hi).1
    · refine (le_of_tendsto (((obs_continuous hi.2).tendsto _).comp (ht (par 0 v))).norm ?_).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      filter_upwards [eventually_gt_atTop 0] with n hn using ((he n hn).2 i hi).2 v
  obtain ⟨h₁,h₂,h₃⟩ := (hf n hn n le_rfl).1 x hx j hj
  exact ⟨h₁,fun hu => (h₂ hu).trans hd,fun i hi =>
    ⟨(h₃ i hi).1.trans (hv i),fun v => ((h₃ i hi).2 v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩⟩

end BandRank

end FoldManifolds

