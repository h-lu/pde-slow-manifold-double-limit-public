module
public import Solution.Alignment.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral inequality for slow modes at the first possible boundary contact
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

def PastBounds (p : Data) (n : ℕ) (s e P₀' N H τ τ' W₀ : ℝ) (Y Z : Path) (φ : ℝ → ℝ) (v : ℝ) :=
  ∀ w ∈ Icc τ v, InBounds p n s e P₀' N (earlyWeight H e τ τ' W₀ φ w) Y Z φ w

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

variable (M₀ : Margin z a r ι P₀' N H)
include M₀

theorem past (h₀ : 0 < W₀)
    (hv : v ∈ Icc τ t) (hw : PastBounds p n s e P₀' N H τ τ' W₀ Y Z φ v)
    (hx : v' ∈ Icc τ v) :
    InBounds p n s e P₀' N (earlyWeight H e τ τ' W₀ φ v) Y Z φ v' :=
  (hw _ hx).enlarge M₀.slow M₀.fast (h.weight_mono M₀.weight h₀.le
    (Icc_subset_Icc_right hv.2 hx) hv hx.2)

theorem early_load (h₀ : 0 < W₀) (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀)
    (hv : v ∈ Icc τ t) (hw : PastBounds p n s e P₀' N H τ τ' W₀ Y Z φ v) (hx : v' ∈ Icc (min τ τ') (earlier φ v)) :
    ‖dSlowLoad p n s e Y Z v'‖ ≤ e*compositionLip p q.b q.C q.l*
      ((N+P₀'+2)*riseWeight H e (min τ τ') W₀ v' + 2*meanDistance Y Z v') := by
  have hi := h.change.earlier.restrict (left_mem_Icc.mpr h.change.order) hv
  rw [h.change.earlier.left] at hi
  obtain ⟨x,hx',rfl⟩ := hi.onto hx
  have ht := Icc_subset_Icc_right hv.2 hx'
  have hh := hw _ hx'
  have hm := h.early_fast ht M₀.width
  have hj := hΔ.trans (h.weight_size M₀.weight h₀.le ht).1
  refine (h.pair.slow_load q.domain (Icc_subset_Icc_left h.first.positive_start.le (h.early_left ht))
    (Icc_subset_Icc_left h.second.positive_start.le (h.early_right ht))).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.first.rate.le (compositionLip_nonneg _ _ _ _)))
  change _ ≤ (N+P₀'+2)*earlyWeight H e τ τ' W₀ φ x + _
  unfold meanDistance
  linarith only [hm,hh.fast,hh.slow,hj]

theorem slow_strict (h₀ : 0 < W₀) (hΔ : rowLoss p q.l q.b q.C*Δ ≤ W₀)
    (hv : v ∈ Icc τ t) (hw : PastBounds p n s e P₀' N H τ τ' W₀ Y Z φ v)
    (hi : ‖slowDiff p n s Y Z (min τ τ')‖ ≤ W₀) :
    ‖slowDiff p n s Y Z (earlier φ v)‖ < P₀'*earlyWeight H e τ τ' W₀ φ v := by
  have ha := h.area hv (fun x hx => (h.past M₀ h₀ hv hw hx).late)
  have h₁ := h.first.positive_start.le.trans h.early_start
  have h₂ := (h.change.earlier.maps hv).1
  have h₃ := (h.early hv).2
  have ht := h₁.trans h₂
  have hf := (h.pair.slow ⟨ht,(le_min_iff.mp h₃).1⟩ (le_min_iff.mp h₃).2).restrict h₁ h₂ le_rfl
  have hm := meanDistance_cont h.first.trace.cont h.second.trace.cont h₁ h₃
  have hr := (riseWeight_cont H e (min τ τ') W₀).continuousOn (s := Icc (min τ τ') (earlier φ v))
  have hc := ((hr.const_mul (N+P₀'+2)).add (hm.const_mul 2)).const_mul
    (e*compositionLip p q.b q.C q.l)
  have hh := hf.accumulate (fun j => mul_nonneg h.first.rate.le (μ_nonneg _ j))
    (right_mem_Icc.mpr h₂) hc (fun _ hx => h.early_load M₀ h₀ hΔ hv hw hx)
  simp only [Pi.add_apply] at hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hr.const_mul _).intervalIntegrable_of_Icc h₂) ((hm.const_mul _).intervalIntegrable_of_Icc h₂),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  exact hh.trans_lt ((add_le_add hi le_rfl).trans_lt (M₀.slow_step h.first.rate h₀ h₂ ha))

end Aligned

end FoldManifolds
