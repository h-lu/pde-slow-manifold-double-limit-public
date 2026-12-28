module
public import Solution.FixedChart.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong derivative bounds extend to both observation endpoints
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
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}
variable {H₀ c₀ c₁ : ℝ}

theorem BiLip.closed_strip {G : Chart} (h : BiLip K G (strip t R)) (hk : 0 ≤ K) (ht : 0 < t)
    (hc : ∀ x ∈ strip t R, ContDiffAt ℝ 1 G x) : Controlled K G (strip t R) := by
  refine ⟨h,fun x hx => ?_⟩
  let V : Set D := timeCL ⁻¹' Ioo 0 t ∩ labelCL ⁻¹' ball 0 R
  have ho : IsOpen V := (isOpen_Ioo.preimage timeCL.continuous).inter
    (isOpen_ball.preimage labelCL.continuous)
  have hi : V ⊆ strip t R := fun y hy =>
    ⟨Ioo_subset_Icc_self hy.1,mem_ball_zero_iff.mp hy.2⟩
  have : (𝓝[Ioo 0 t] x.fst).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht.ne]; exact hx.1)
  have hf (u : D) : ‖u‖ ≤ K*‖fderiv ℝ G x u‖ ∧ ‖fderiv ℝ G x u‖ ≤ K*‖u‖ := by
    have hv : Tendsto (fun s => par s x.snd) (𝓝[Ioo 0 t] x.fst) (𝓝 x) :=
      (par_hasDerivAt x.fst x.snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hd := (((hc x hx).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := u))).tendsto.comp hv
    have hb : ∀ᶠ s in 𝓝[Ioo 0 t] x.fst, par s x.snd ∈ V :=
      Eventually.mono self_mem_nhdsWithin fun _ hs => ⟨hs,mem_ball_zero_iff.mpr hx.2⟩
    have h₀ := hb.mono fun _ hs => (h.mono le_rfl hi).derivative_bounds ho hs
      ((hc _ (hi hs)).differentiableAt one_ne_zero) u
    exact ⟨ge_of_tendsto (hd.norm.const_mul K) (h₀.mono fun _ hu => hu.1),
      le_of_tendsto hd.norm (h₀.mono fun _ hu => hu.2)⟩
  have hs := split_of_bound hk fun v => (hf v).1
  exact ⟨hc _ hx,hs,ContinuousLinearMap.opNorm_le_bound _ hk fun v => (hf v).2,
    hs.dagger_bound hk fun v => (hf v).1⟩

namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H N E₀ δ S)
include q

theorem strip_control :
    Controlled (bandChartCost p l b C M e H N E₀) (lift n (S.m e n).ψ) (strip (horizon p e) (2*p.r)) :=
  q.bilip.closed_strip (bandChartCost_pos _ _ _ _ _ _ _ _ _).le
    (by have := q.chain.parameter.1; have := q.force.entry; unfold horizon; positivity)
    fun _ hx => q.smooth_lift (q.in_domain hx)

theorem embedding :
    Embedded n (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) ∧
      BiLip (bandChartCost p l b C M e H N E₀) (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) := by
  refine q.strip_control.embedded (bandChartCost_pos _ _ _ _ _ _ _ _ _).le
    (fun _ hx => ⟨hx.1,hx.2.2⟩) (fun _ hx => hx.2.1) ?_
  intro x hx
  have hd := jetDomain_mem q.force.order q.force.entry q.chain.parameter.1
    (show x ∈ timeBox 0 (horizon p e) (2*p.r) from ⟨hx.1,hx.2.2⟩)
  have hh := q.base_retained hd.1
  rw [base_formula,Function.comp_apply,active_fixed hx.2.1] at hh
  exact hh

end BandRecovery


end FoldManifolds
