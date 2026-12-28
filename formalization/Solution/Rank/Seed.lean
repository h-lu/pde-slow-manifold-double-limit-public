module
public import Solution.Rank.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank limits at the starting section for varying labels and directions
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

theorem quadratic_tail_limit (hr : Tendsto r φ atTop) (D : ℝ) :
    Tendsto (fun i => D * (r i:ℝ)^(-2:ℝ)) φ (𝓝 0) := by
  simpa only [mul_zero] using! (((tendsto_rpow_neg_atTop zero_lt_two).comp
    (tendsto_natCast_atTop_atTop.comp hr)).const_mul D)

theorem distance_limit {B : Type} [NormedAddCommGroup B] {u v : ι → B} {y : B}
    {d : ι → ℝ} (hv : Tendsto v φ (𝓝 y)) (hd : Tendsto d φ (𝓝 0))
    (hu : ∀ᶠ i in φ, ‖u i - v i‖ ≤ d i) : Tendsto u φ (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv ⊢
  have hh := hd.add hv
  rw [zero_add] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) (hu.mono fun i hi =>
      (norm_sub_le_norm_sub_add_norm_sub _ (v i) _).trans (add_le_add hi le_rfl))

theorem large_active (p : Data) (e : ℝ) (hn : J p e ≤ n) (w : W) :
    activeLow p n e w = activeLow p pde e w := by
  rw [activeLow_apply,activeLow_apply,clip_pde,low,clip_nest (J_pos p e) hn]

theorem activeLow_limit (p : Data) (e : ℝ) (hr : Tendsto r φ atTop)
    (hw : Tendsto w φ (𝓝 z)) :
    Tendsto (fun i => activeLow p (r i) e (w i)) φ (𝓝 (activeLow p pde e z)) := by
  refine (((activeLow p pde e).continuous.tendsto _).comp hw).congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (J p e))] with i hi
  exact (large_active p e hi _).symm

theorem activeSeed_deriv (hg : EntranceData p n k) (hz : ‖z‖ < 2*p.r)
    (e : ℝ) (A : ℝ → ℝ) (a : W) :
    fderiv ℝ (activeSeed p n e A k) z a =
      pt (fderiv ℝ (baseLift p n k) (activeLow p n e z) (activeLow p n e a))
        (ext (activeLow p n e a)) := by
  have he : activeSeed p n e A k = fun w =>
      pt (baseLift p n k (activeLow p n e w)+flat (A (past p e)-ub p)) (ext (activeLow p n e w)) := by
    ext1 w
    have hh : clip n (activeLow p n e w) = activeLow p n e w := by
      rw [activeLow_apply,low,clip_comm,clip_idem]
    simp only [activeSeed,seed,Function.comp_apply,baseLift,baseField,hh]
  rw [he]
  exact pt_fderiv ((((baseLift_smooth hg (activeLow_mem n e hz).1.2).differentiableAt
    one_ne_zero).hasFDerivAt.comp z (activeLow p n e).hasFDerivAt).add_const _)
    (extLI.toContinuousLinearMap.hasFDerivAt.comp z (activeLow p n e).hasFDerivAt) a

namespace RootDomain
variable (h : RootDomain p δ) (hg : ∀ n, EntranceData p n (κ n))
  (hr : Tendsto r φ atTop) (hz : ‖z‖ < 2*p.r) (hw : Tendsto w φ (𝓝 z))
include h hg hr hz hw

theorem seed_limit (e : ℝ) (A : ℝ → ℝ) :
    Tendsto (fun i => activeSeed p (r i) e A (κ (r i)) (w i)) φ
      (𝓝 (activeSeed p pde e A (κ pde) z)) := by
  refine distance_limit (((activeSeed_smooth (hg pde) hz e A).continuousAt.tendsto).comp hw)
    (quadratic_tail_limit hr (2*inverseScale p)) ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (J p e)),
    hw.norm.eventually (gt_mem_nhds hz)] with i hi hi'
  have h₀ := h.seed_rank (hg (r i)) (hg pde) ((J_pos p e).trans_le hi) (Subrank.top _)
    (activeLow_mem (r i) e hi').1 (s := p.h) ⟨by linarith [h.order],le_rfl⟩ e A
  rw [obs_self,sub_self,zero_sub,large_active p e hi] at h₀
  rw [Function.comp_apply,activeSeed,Function.comp_apply,large_active p e hi]
  exact h₀

theorem pair_limit (e : ℝ) :
    Tendsto (fun i => pairLift p (r i) (κ (r i)) (activeLow p (r i) e (w i))) φ
      (𝓝 (pairLift p pde (κ pde) (activeLow p pde e z))) := by
  have hh := (pairLift_smooth (hg pde) (activeLow_mem pde e hz).1.2).continuousAt.tendsto.comp
    (activeLow_limit p e hr hw)
  refine distance_limit hh (quadratic_tail_limit hr (2*inverseScale p)) ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    hw.norm.eventually (gt_mem_nhds hz)] with i hi hi'
  have ha := (activeLow_mem (r i) e hi').1
  rw [Function.comp_apply,pairLift_apply ha,pairLift_apply ((Subrank.top _).ball ha),
    basePair,basePair,pt_sub,sub_self,pt_fast_norm]
  have hu := h.rank (hg (r i)) (hg pde) hi (Subrank.top _) ha (s := p.h)
    ⟨by linarith [h.order],le_rfl⟩
  rwa [lower_self,sub_self,zero_sub] at hu

end RootDomain

theorem RootStability.seed_variation_limit (h : RootStability p δ R)
    (hg : ∀ n, EntranceData p n (κ n)) (hr : Tendsto r φ atTop) (hz : ‖z‖ < 2*p.r)
    (hw : Tendsto w φ (𝓝 z)) (hv : Tendsto v φ (𝓝 a)) (e : ℝ) (A : ℝ → ℝ) :
    Tendsto (fun i => fderiv ℝ (activeSeed p (r i) e A (κ (r i))) (w i) (v i)) φ
      (𝓝 (fderiv ℝ (activeSeed p pde e A (κ pde)) z a)) := by
  let f := activeSeed p pde e A (κ pde)
  have h₁ : ContinuousAt (fun u : W × W => fderiv ℝ f u.1 u.2) (z,a) :=
    (((activeSeed_smooth (hg pde) hz e A).continuousAt_fderiv one_ne_zero).comp
      continuousAt_fst).clm_apply continuousAt_snd
  have hb := (quadratic_tail_limit hr (rootRankLip p R)).mul (activeLow_limit p e hr hv).norm
  rw [zero_mul] at hb
  refine distance_limit (h₁.tendsto.comp (hw.prodMk_nhds hv)) hb ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (J p e)),
    hw.norm.eventually (gt_mem_nhds hz)] with i hi hi'
  have ha := activeLow_mem (r i) e hi'
  have hu : clip (r i) (activeLow p (r i) e (v i)) = clip pde (activeLow p (r i) e (v i)) := by
    rw [clip_pde,activeLow_apply,low,clip_comm,clip_idem]
  have ht := h.derivative_rank (hg (r i)) (hg pde) ((J_pos p e).trans_le hi)
    (Subrank.top _) ha.1 _ hu
  simp only [Function.comp_apply,f,activeSeed_deriv (hg _) hi',← large_active p e hi,
    pt_sub,sub_self,pt_fast_norm]
  exact ht

end FoldManifolds
