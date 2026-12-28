module
public import Solution.Alignment.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential comparison in the earlier slow time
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

def riseWeight (H e τ W₀ v : ℝ) := W₀ * Real.exp (H*e*(v-τ))

theorem riseWeight_cont (H e τ W₀ : ℝ) : Continuous (riseWeight H e τ W₀) := by
  unfold riseWeight; fun_prop

@[simp] theorem riseWeight_left (H e τ W₀ : ℝ) : riseWeight H e τ W₀ τ = W₀ := by
  simp [riseWeight]

theorem riseWeight_mono (hH : 0 < H) (he : 0 < e) (hW : 0 ≤ W₀) (τ : ℝ) :
    Monotone (riseWeight H e τ W₀) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (mul_pos hH he).le)) hW

theorem riseWeight_ge (hH : 0 < H) (he : 0 < e) (hW : 0 ≤ W₀) (hv : τ ≤ v) :
    W₀ ≤ riseWeight H e τ W₀ v :=
  (riseWeight_left _ _ _ _).symm.trans_le (riseWeight_mono hH he hW τ hv)

theorem riseWeight_integral (H e τ W₀ : ℝ) (hv : τ ≤ v) :
    H*e*(∫ x in τ..v, riseWeight H e τ W₀ x) = riseWeight H e τ W₀ v-W₀ := by
  have hw : TimeCurve τ v (riseWeight H e τ W₀) (fun x => H*e*riseWeight H e τ W₀ x) := by
    have hc := (riseWeight_cont H e τ W₀).continuousOn (s := Icc τ v)
    refine ⟨hc,hc.const_mul _,fun t _ => ?_⟩
    unfold riseWeight
    convert ((((hasDerivAt_id' t).sub_const τ).const_mul (H*e)).exp).const_mul W₀ using 1
    ring
  rw [← intervalIntegral.integral_const_mul,hw.ftc (right_mem_Icc.mpr hv),riseWeight_left]

theorem Balance.slow_step (h : Balance z P₀' N H) (he : 0 < e) (h₀ : 0 < W₀)
    (hv : τ ≤ v) (harea : e*D₁ ≤ 2*z.d*riseWeight H e τ W₀ v) :
    W₀ + e*compositionLip p q.b q.C q.l*((N+P₀'+2)*(∫ x in τ..v, riseWeight H e τ W₀ x) + 2*D₁)
      < P₀'*riseWeight H e τ W₀ v := by
  have hi := riseWeight_integral H e τ W₀ hv
  have hw := riseWeight_ge h.weight he h₀.le hv
  have hp := h₀.trans_le hw
  have hj : 0 ≤ ∫ x in τ..v, riseWeight H e τ W₀ x :=
    intervalIntegral.integral_nonneg hv (fun _ _ => mul_nonneg h₀.le (Real.exp_pos _).le)
  have hk := mul_le_mul_of_nonneg_right h.drift (mul_nonneg he.le hj)
  have hl := mul_le_mul_of_nonneg_right h.area hp.le
  linarith only [mul_le_mul_of_nonneg_left harea (compositionLip_nonneg p q.b q.C q.l),
    hk,hl,hi,hw,h₀,le_mul_of_one_le_left hp.le h.slow]

def earlyWeight (H e τ τ' W₀ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  riseWeight H e (min τ τ') W₀ (earlier φ x)

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

theorem weight_cont (H W₀ : ℝ) : ContinuousOn (earlyWeight H e τ τ' W₀ φ) (Icc τ t) :=
  (riseWeight_cont _ _ _ _).comp_continuousOn h.change.earlier.cont

theorem weight_left (H W₀ : ℝ) : earlyWeight H e τ τ' W₀ φ τ = W₀ := by
  rw [earlyWeight,h.change.earlier.left,riseWeight_left]

theorem weight_mono (hH : 0 < H) (hW : 0 ≤ W₀) :
    MonotoneOn (earlyWeight H e τ τ' W₀ φ) (Icc τ t) :=
  fun _ hx _ hy hxy => riseWeight_mono hH h.first.rate hW _
    (h.change.earlier.mono.monotoneOn hx hy hxy)

theorem weight_size (hH : 0 < H) (hW : 0 ≤ W₀) (hv : v ∈ Icc τ t) :
    earlyWeight H e τ τ' W₀ φ v ∈ Icc W₀ (W₀*Real.exp (H*(2*p.b))) := by
  refine ⟨riseWeight_ge hH h.first.rate hW (h.change.earlier.maps hv).1,?_⟩
  have hh := clock_on_test q.domain.entry h.first.rate
    (Icc_subset_Icc_right h.first.test (h.low_time hv))
  have hi : e*(earlier φ v-min τ τ') ≤ 2*p.b := by
    unfold clock at hh
    linarith only [(abs_le.mp hh).1,mul_nonneg h.first.rate.le
      (h.first.positive_start.le.trans h.early_start),
      mul_le_mul_of_nonneg_left (show earlier φ v ≤ v from min_le_left _ _) h.first.rate.le]
  unfold earlyWeight riseWeight
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hi hH.le)) hW

end Aligned

end FoldManifolds
