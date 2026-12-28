module
public import Solution.Delay.Signed
public import Solution.Alignment.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of the clock by the running minimum along increasing sweeps
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {K b C M e t u v s r a c A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
variable {f F G φ ψ Ω φ' ψ' : ℝ → ℝ} {α β γ Δ R₀ ι ρ D₃ D₄ T t₀ t₁ s₀ s₁ : ℝ}
variable {x y : X} {Y Z : Path} {z w z' : W}
variable {d : FrozenPlan p K} {a' b' : ℝ}
variable {h : BranchPlan d} {ζ : ℝ → W}

structure SignedRange (h : BranchPlan d) (r c : ℝ) : Prop where
  positive : 0 < c
  radius : r ∈ Ioc 0 h.Z₀
  weak : h.verticalCost r ≤ 1
  signed : ∀ n a, |a| < d.A → ∀ z, ‖z‖ < r →
    ∀ v : ℝ, |v| ≤ d.V →
      (v ≤ d.B n (par a z) → c*(d.B n (par a z)-v) ≤ d.velocity n (par a z,v)) ∧
      (d.B n (par a z) ≤ v → d.velocity n (par a z,v) ≤ c*(d.B n (par a z)-v))

theorem BranchPlan.signed_range (h : BranchPlan d) :
    ∃ c > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), SignedRange h r c := by
  obtain ⟨c,hc,δ,hδ,hh⟩ := h.signed
  refine ⟨c,hc,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min h.room.1 hδ.1),tiny_mul (3*h.C) one_pos] with r hr hw
  exact ⟨hc,⟨hr.1,(le_min_iff.mp hr.2).1⟩,hw.le,fun n x hx z hz =>
    hh n x hx z (hz.trans_le (le_min_iff.mp hr.2).2)⟩

structure Sweep (h : BranchPlan d) (n : ℕ) (r c L e t₀ u : ℝ) (φ ψ : ℝ → ℝ) (ζ : ℝ → W)
    : Prop extends SignedRange h r c where
  step : e ∈ Ioc 0 1
  cost : 0 < L
  curve : TimeCurve t₀ u φ ψ
  mean : MonotoneOn φ (Icc t₀ u)
  entry : φ t₀ ≤ h.af n (ζ t₀)
  size : ∀ t ∈ Icc t₀ u, |φ t| < d.A
  value : ∀ t ∈ Icc t₀ u, |clock p e t| ≤ d.V
  wave : ∀ t ∈ Icc t₀ u, ‖ζ t‖ < r
  speed : ∀ s ∈ Icc t₀ u, ∀ t ∈ Icc t₀ u, ‖ζ t-ζ s‖ ≤ e*|t-s|
  strain : ∀ t ∈ Icc t₀ u, 0 ≤ ψ t
  close : ∀ t ∈ Icc t₀ u,
    |ψ t - d.velocity n (par (φ t) (ζ t),clock p e t)| ≤ L*e

namespace Sweep
variable (g : Sweep h n r c L e t₀ u φ ψ ζ)
include g

theorem deviation (ht : t ∈ Icc t₀ u) :
    clock p e t - d.B n (par (φ t) (ζ t)) ≤ (L/c)*e := by
  have hc := g.positive
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  rcases le_total (clock p e t) (d.B n (par (φ t) (ζ t))) with hv|hv
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hc.le).trans
      (mul_pos g.cost g.step.1).le
  have hh := (g.signed n _ (g.size _ ht) _ (g.wave _ ht) _ (g.value _ ht)).2 hv
  linarith [(abs_le.mp (g.close _ ht)).2,g.strain _ ht]

theorem fold_cont : ContinuousOn (fun t => h.af n (ζ t)) (Icc t₀ u) := by
  refine (LipschitzOnWith.of_dist_le_mul (K :=
    ⟨(h.C/h.c)*e,mul_nonneg (div_pos h.pos h.cpos).le g.step.1.le⟩) ?_).continuousOn
  intro x hx y hy
  simp only [Real.dist_eq]
  change _ ≤ h.C/h.c*e*|x-y|
  rw [mul_assoc]
  have hi := g.radius.2.trans h.room.2
  exact (h.af_lipschitz n ((g.wave _ hx).trans_le hi) ((g.wave _ hy).trans_le hi)).trans
    (mul_le_mul_of_nonneg_left (g.speed _ hy _ hx) (div_pos h.pos h.cpos).le)

theorem lower (ht : t ∈ Icc t₀ u) :
    clock p e t - h.clipped n (φ t) (ζ t) ≤ (L/c)*e := by
  unfold BranchPlan.clipped
  rcases le_total (φ t) (h.af n (ζ t)) with hle|hle
  · rw [min_eq_left hle]
    exact g.deviation ht
  rw [min_eq_right hle]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1
    ((g.curve.value.sub g.fold_cont).mono (Icc_subset_Icc_right ht.2))
    ⟨sub_nonpos.mpr g.entry,sub_nonneg.mpr hle⟩
  have hs' := Icc_subset_Icc_right ht.2 hs
  have hw := (abs_le.mp (h.B_wave n (h.minimizer n
    ((g.wave _ ht).trans_le (g.radius.2.trans h.room.2))).1 g.radius.2
      (g.wave _ hs') (g.wave _ ht))).2
  have hi := (mul_le_of_le_one_left (norm_nonneg (ζ s-ζ t)) g.weak).trans (g.speed _ ht _ hs')
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs.2)] at hi
  have hh := g.deviation hs'
  have hmin := (h.displacement_bounds n ((g.wave _ hs').trans_le g.radius.2)
    (h.minimizer n ((g.wave _ ht).trans_le (g.radius.2.trans h.room.2))).1).1
  have hh' := (mul_nonneg (half_pos h.cpos).le (sq_nonneg _)).trans hmin
  rw [sub_eq_zero.mp he] at hh
  unfold FoldPlan.level at hh'
  unfold clock at hh ⊢
  linarith

end Sweep

end FoldManifolds
