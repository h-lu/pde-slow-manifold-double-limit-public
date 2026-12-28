module
public import Solution.JetSum.Series
public import Solution.JetSum.Clock
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator-norm convergence and differentiation of the infinite series
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

theorem logLoss_limit (hh : 1/2 < p.h) : Tendsto (logLoss p) atTop (𝓝 0) := by
  have hd := deltaH_pos p hh
  have h₁ := (tendsto_rpow_neg_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (h₁.mul_const (Real.log 2)).add h₂
  rw [zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  change (j:ℝ)^(-deltaH p)*Real.log 2 + Real.log j/(j:ℝ)^(deltaH p) = _
  rw [logLoss,Real.log_mul (by norm_num) (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
  ring

theorem uniform_of_block_bound {α B : Type} [NormedAddCommGroup B] {U : Set α} {A : ℕ → α → B}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (j : ℕ)
    (ha : ∀ m ≥ j, ∀ r ≥ m, ∀ x ∈ U, ‖A r x-A m x‖ ≤ b m) :
    UniformCauchySeqOn A atTop U := by
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((hb.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop j))
  refine ⟨n,fun m hm r hr x hx => ?_⟩
  rcases le_total m r with h|h
  · rw [dist_comm,dist_eq_norm]
    exact (ha m (hn m hm).2 r h _ hx).trans_lt (hn m hm).1
  rw [dist_eq_norm]
  exact (ha r (hn r hr).2 m h _ hx).trans_lt (hn r hr).1

theorem smooth_limit {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {U : Set V}
    {g : V → B} {f : ℕ → V → B} (ho : IsOpen U)
    (hs : ∀ j, ∀ x ∈ U, ContDiffAt ℝ 1 (f j) x)
    (ht : ∀ x ∈ U, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hc : UniformCauchySeqOn (fun j => fderiv ℝ (f j)) atTop U) :
    (∀ x ∈ U, ContDiffAt ℝ 1 g x) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (f j)) (fderiv ℝ g) atTop U := by
  choose! L hL using fun x (hx : x ∈ U) => cauchySeq_tendsto_of_complete
    (show CauchySeq (fun j => fderiv ℝ (f j) x) from hc.cauchy_map hx)
  have hu := hc.tendstoUniformlyOn_of_tendsto hL
  have hd (x) (hx : x ∈ U) : HasFDerivAt g (L x) x :=
    hasFDerivAt_of_tendstoUniformlyOn ho hu (fun j y hy =>
      ((hs j y hy).differentiableAt one_ne_zero).hasFDerivAt) ht hx
  have hl : ContinuousOn L U := hu.continuousOn (Eventually.frequently (Eventually.of_forall
    fun j y hy => ((hs j y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt))
  exact ⟨fun _ hx => contDiffAt_one_iff.mpr ⟨_,_,ho.mem_nhds hx,hl,hd⟩,
    hc.tendstoUniformlyOn_of_tendsto (fun x hx => by rw [(hd x hx).fderiv]; exact hL _ hx)⟩

end FoldManifolds

