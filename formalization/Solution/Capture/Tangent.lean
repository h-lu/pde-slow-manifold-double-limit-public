module
public import Solution.Capture.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The invariance identity in the coefficient equations for the gap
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
variable {f₀ f₁ : ℝ → X}

theorem FrozenPlan.tangent_mode (d : FrozenPlan p K) (n : ℕ)
    (ha : |a| ≤ d.A) (hv : |x 0| ≤ d.V) (hz : ‖tail x‖ < d.Z)
    (hf : Regular p 0 (d.point n (par a x))) (j : ℕ) :
    -μ p j*d.G n (par a x) j + Q (fastInput p n 0 (d.point n (par a x))) j =
      (fderiv ℝ (d.G n) (par a x) (d.speed n (par a x) • par 1 0)) j := by
  have hd := d.graph_derivative n hv hz a
  rw [vOf_decompose] at hd
  have hd' : HasDerivAt (fun t => d.G n (par t x) j)
      (fderiv ℝ (d.G n) (par a x) (par 1 0) j) a :=
    (coeffCL j).hasFDerivAt.comp_hasDerivAt a hd
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← hd'.deriv,mul_comm (d.speed n _)]
  by_cases hj : j = 0
  · subst j
    have hh (t) : d.G n (par t x) 0 = 0 := by
      apply d.graph_mean
      exact ⟨hv.trans_lt d.vroom,by rw [par_snd,← ext_tail,norm_ext]; exact hz⟩
    simp only [hh,deriv_const',Q_apply,ite_eq_left,mul_zero,zero_add,zero_mul]
  have hh := d.graph_invariant n ha hv hz j (Nat.pos_of_ne_zero hj)
  simp only [vOf_decompose] at hh
  rw [Q_apply,ite_eq_right hj,fastInput,P_apply,composeX,pack_apply hf.1]
  exact hh

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u) (m₀ : CaptureRoom q a r)
include h m₀

theorem tangent_mode (hs : s ∈ Icc 0 u) (j : ℕ) :
    let x := footCL (Y s);
    -μ p j*q.block.G n x j + Q (fastInput p n 0 (q.block.foot n (Y s))) j =
      (fderiv ℝ (q.block.G n) x (q.block.speed n x • par 1 0)) j := by
  have hz : ‖tail (Y s).snd‖ < q.block.Z := by
    rw [← norm_ext,ext_tail]
    exact ((wave_slow _).trans (h.amplitude _ hs)).trans_lt m₀.radius.2
  have hf := q.domain.field_reg (h.graph_region m₀ hs)
  unfold FrozenPlan.foot at hf ⊢
  simp only [footCL_apply] at hf ⊢
  exact q.block.tangent_mode n (h.mean_range hs).le (h.slow_range hs) hz hf j

theorem gap_derivative (hs : s ∈ Ioo (3*a/e) u) (j : ℕ) :
    HasDerivAt (fun v => q.block.gap n (Y v) j)
      (-(if j = 0 then μ p 1 else μ p j)*q.block.gap n (Y s) j +
        q.transverseInput n e Y s j) s := by
  have hi : s ∈ Ioo 0 u := ⟨h.positive_start.trans hs.1,hs.2⟩
  have hi' := Ioo_subset_Icc_self hi
  have hv := (h.curve q.domain (h.slow_age.trans h.in_range)).derive _
    (Ioo_subset_Ioo h.slow_age le_rfl hs)
  have hd := (coeffCL j).hasFDerivAt.comp_hasDerivAt s
    (((q.block.graph_jets n).hasFDerivAt (h.label_mem m₀ hi')).comp_hasDerivAt s
      (footCL.hasFDerivAt.comp_hasDerivAt s hv))
  have hh := h.heat_fast.fluctuation.ode s hi j
  have ht := h.tangent_mode m₀ hi' j
  have ht' : -(if j = 0 then μ p 1 else μ p j)*q.block.G n (footCL (Y s)) j =
      -μ p j*q.block.G n (footCL (Y s)) j := by
    split
    · subst j
      rw [q.block.graph_mean n (h.label_mem m₀ hi'),mul_zero,mul_zero]
    · rfl
  have he : q.correction n e Y s = footCL (fullSpeed p n e Y s) -
      q.block.speed n (footCL (Y s)) • par 1 0 := by
    rw [footCL_apply,show ∀ v : ℝ, v • par 1 0 = par v 0 from fun v => by
      change par (v*1) (v • (0:W)) = _; rw [mul_one,smul_zero],par_sub,sub_zero]
    rfl
  convert hh.sub hd using 1
  · rfl
  rw [PreparedModel.transverseInput,he,map_sub,PreparedModel.residualField,P_sub,Q_sub,
    FrozenPlan.gap]
  simp only [Function.comp_apply,fastInput,fastPath,lp.coeFn_sub,Pi.sub_apply,coeffCL_apply] at *
  linarith only [ht,ht']

end Flight

end FoldManifolds
