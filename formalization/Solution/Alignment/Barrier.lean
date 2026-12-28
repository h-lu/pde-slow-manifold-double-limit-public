module
public import Solution.Alignment.Forcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison with fixed barriers on a past interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}

theorem TimeCurve.below (h : TimeCurve τ t φ φ') (h₀ : φ τ < c)
    (hg : ∀ v ∈ Icc τ t, φ v = c → φ' v < 0) (ht : τ ≤ t) : φ t < c := by
  refine strict_barrier h.value h₀ (fun v hv he => ?_) t (right_mem_Icc.mpr ht)
  have hv' := Ioc_subset_Icc_self hv
  have hi : Icc τ t ∈ 𝓝[<] v :=
    mem_of_superset (Ioo_mem_nhdsLT hv.1) (fun _ hx => ⟨hx.1.le,hx.2.le.trans hv.2⟩)
  have hh := ((h.speed v hv').tendsto.mono_left (nhdsWithin_le_of_mem hi)).eventually
    (gt_mem_nhds (hg v hv' he))
  filter_upwards [Ioo_mem_nhdsLT hv.1,hh] with w hw hn
  exact ⟨_,h.derive w ⟨hw.1,hw.2.trans_le hv.2⟩,hn⟩

theorem TimeCurve.inside (h : TimeCurve τ t φ φ') (h₀ : |φ τ| < c)
    (hg : ∀ v ∈ Icc τ t, (φ v = c → φ' v < 0) ∧ (φ v = -c → 0 < φ' v))
    (ht : τ ≤ t) : |φ t| < c := by
  have hh : TimeCurve τ t (fun s => -φ s) (fun s => -φ' s) :=
    ⟨h.value.neg,h.speed.neg,fun _ hv => (h.derive _ hv).neg⟩
  refine abs_lt.mpr ⟨?_,h.below (abs_lt.mp h₀).2 (fun _ hv => (hg _ hv).1) ht⟩
  exact neg_lt.mp (hh.below (neg_lt.mp (abs_lt.mp h₀).1) (fun _ hv he =>
    neg_neg_of_pos ((hg _ hv).2 (neg_eq_iff_eq_neg.mp he))) ht)

theorem Diffusion.constant (h : Diffusion ν τ t f g)
    (ha : 0 ≤ a) (hν : ∀ j, a ≤ ν j) (h₀ : ‖f τ‖ < c)
    (hg : ∀ v ∈ Icc τ t, ‖g v‖ ≤ a*c) : ‖f t‖ < c :=
  h.under ha hν (m := fun _ => c) (m' := fun _ => 0)
    ⟨continuousOn_const,continuousOn_const,fun _ _ => hasDerivAt_const _ _⟩
    h₀ (fun _ hv => (hg _ hv).trans_eq (add_zero _).symm) (right_mem_Icc.mpr h.order)

theorem Diffusion.accumulate (h : Diffusion ν τ u f g)
    (hν : ∀ j, 0 ≤ ν j) (ht : t ∈ Icc τ u) (hb : ContinuousOn ψ (Icc τ t))
    (hg : ∀ v ∈ Icc τ t, ‖g v‖ ≤ ψ v) : ‖f t‖ ≤ ‖f τ‖ + ∫ v in τ..t, ψ v := by
  have hh (v : ℝ) (hv : 0 ≤ v) (x : X) : ‖fieldHeat ν v x‖ ≤ ‖x‖ := by
    simpa using fieldHeat_decay (le_refl (0:ℝ)) hν hv x
  rw [h.integral hν ht]
  exact (norm_add_le _ _).trans (add_le_add (hh _ (sub_nonneg.mpr ht.1) _)
    (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall
      (fun _ hv => (hh _ (sub_nonneg.mpr hv.2) _).trans (hg _ (Ioc_subset_Icc_self hv))))
        (hb.intervalIntegrable_of_Icc ht.1)))

end FoldManifolds

