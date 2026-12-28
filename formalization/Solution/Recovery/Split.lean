module
public import Solution.Recovery.Distance
public import Solution.Tangent.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full differential rank, including the two observation endpoints
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {a d P₀ : ℝ}

variable {G : Chart} {U₀ V₀ : Set D}

theorem BiLip.derivative_bounds (h : BiLip K G V₀) (hV : IsOpen V₀) (hx : x ∈ V₀)
    (hd : DifferentiableAt ℝ G x) (u : D) :
    ‖u‖ ≤ K*‖fderiv ℝ G x u‖ ∧ ‖fderiv ℝ G x u‖ ≤ K*‖u‖ := by
  have hh : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hh' : HasDerivAt (fun t : ℝ => G (x+t • u)) (fderiv ℝ G x u) 0 :=
    (show HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • u) by
      simpa using hd.hasFDerivAt).comp_hasDerivAt 0 hh
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t • u ∈ V₀ :=
    (hh.continuousAt.eventually (hV.eventually_mem (show x+(0:ℝ) • u ∈ V₀ by
      simpa using hx))).filter_mono nhdsWithin_le_nhds
  have hr := hh'.tendsto_slope_zero_right.norm
  constructor
  · refine ge_of_tendsto (hr.const_mul K) ?_
    filter_upwards [ht,self_mem_nhdsWithin] with t ht' ht₀
    have hp : 0 < t := ht₀
    have hv := (h _ ht' _ hx).1
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hv
    simp only [zero_add,zero_smul,add_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp]
    rw [mul_left_comm,le_inv_mul_iff₀ hp]
    exact hv
  · refine le_of_tendsto hr ?_
    filter_upwards [ht,self_mem_nhdsWithin] with t ht' ht₀
    have hp : 0 < t := ht₀
    have hv := (h _ ht' _ hx).2
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hv
    simp only [zero_add,zero_smul,add_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp]
    rw [inv_mul_le_iff₀ hp,mul_left_comm]
    exact hv

theorem BiLip.controlled (h : BiLip K G V₀) (hk : 0 ≤ K) (hV : IsOpen V₀)
    (hc : ∀ x ∈ V₀, ContDiffAt ℝ 1 G x) : Controlled K G V₀ := by
  refine ⟨h,fun x hx => ?_⟩
  have hh := h.derivative_bounds hV hx ((hc _ hx).differentiableAt one_ne_zero)
  have hs := split_of_bound hk fun v => (hh v).1
  exact ⟨hc _ hx,hs,ContinuousLinearMap.opNorm_le_bound _ hk fun v => (hh v).2,
    hs.dagger_bound hk fun v => (hh v).1⟩

theorem BiLip.mono (h : BiLip K G V₀) (hK : K ≤ C) (hs : U₀ ⊆ V₀) : BiLip C G U₀ := by
  intro x hx y hy
  have hu := h x (hs hx) y (hs hy)
  exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),
    hu.2.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩

theorem Controlled.mono (h : Controlled K G V₀) (hK : K ≤ C) (hs : U₀ ⊆ V₀) :
    Controlled C G U₀ := by
  refine ⟨h.1.mono hK hs,fun x hx => ?_⟩
  obtain ⟨hd,hi,ha,hb⟩ := h.2 x (hs hx)
  exact ⟨hd,hi,ha.trans hK,hb.trans hK⟩

theorem Embedded.mono (h : Embedded n G V₀) (hb : BiLip K G V₀) (hk : 0 ≤ K) (hs : U₀ ⊆ V₀) :
    Embedded n G U₀ := ⟨(hb.mono le_rfl hs).embedding hk,fun x hx => h.2 x (hs hx)⟩

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
include q

theorem controlled :
    Controlled (chartCost p l b C M e H N E₀) (lift n (S.m e n).ψ) (jetDomain p e) :=
  q.bilip.controlled (chartCost_pos _ _ _ _ _ _ _ _ _).le (jetDomain_open p e)
    fun _ hx => q.smooth_lift hx

theorem strip_control :
    Controlled (chartCost p l b C M e H N E₀) (lift n (S.m e n).ψ) (strip (horizon p e) (2*p.r)) :=
  q.controlled.mono le_rfl fun _ hx => jetDomain_mem q.force.order q.force.entry q.chain.parameter.1 hx

theorem embedding :
    Embedded n (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) ∧
      BiLip (chartCost p l b C M e H N E₀) (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) := by
  refine q.strip_control.embedded (chartCost_pos _ _ _ _ _ _ _ _ _).le
    (fun _ hx => ⟨hx.1,hx.2.2⟩) (fun _ hx => hx.2.1) ?_
  intro x hx
  have hd := jetDomain_mem q.force.order q.force.entry q.chain.parameter.1
    (show x ∈ timeBox 0 (horizon p e) (2*p.r) from ⟨hx.1,hx.2.2⟩)
  have hh := q.base_retained hd.1
  rw [base_formula,Function.comp_apply,active_fixed hx.2.1] at hh
  exact hh

end RecoveryPlan

end FoldManifolds

