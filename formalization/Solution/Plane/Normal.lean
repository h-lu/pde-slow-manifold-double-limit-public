module
public import Solution.Plane.Basis
public import Solution.Tangent.Iterations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality tests for full lifted tangent projections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}


variable {P Q : Col}

def NormalRow (P : Col) (m : ℕ) (η : ℝ) :=
  ∃ r : ℝ, ∀ v, |(P v).fst m-r*(P v).snd m| ≤ η*‖P v‖

def CoversRow (P : Col) (m : ℕ) (η : ℝ) :=
  ∀ α β : ℝ, |α| ≤ 1 → |β| ≤ 1 → ∃ v, ‖P v-singlePair m α β‖ ≤ η

theorem axis_inner (j : ℕ) (x : X) : inner ℝ (axis j) x = x j := by
  refine (coord_inner _ _).unique ?_
  apply (hasSum_ite_eq j (x j) _).congr_fun
  intro i
  by_cases hi : i = j <;> simp [hi]

theorem row_inner (m : ℕ) (a b : ℝ) (x : E) :
    inner ℝ (singlePair m a b) x = a*x.fst m + b*x.snd m := by
  change inner ℝ (a • axis m) x.fst + inner ℝ (b • axis m) x.snd = _
  rw [real_inner_smul_left,real_inner_smul_left,axis_inner,axis_inner]

theorem row_norm (m : ℕ) (a b : ℝ) : ‖singlePair m a b‖^2 = a^2+b^2 := by
  rw [← real_inner_self_eq_norm_sq,row_inner,singlePair_fst,singlePair_snd,sq,sq]

theorem NormalRow.unit (h : NormalRow P m η) :
    ∃ a b, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ‖singlePair m a b‖ = 1 ∧
      ∀ v, |inner ℝ (singlePair m a b) (P v)| ≤ η*‖P v‖ := by
  obtain ⟨r,hr⟩ := h
  let d := ‖singlePair m 1 (-r)‖
  have hd : d^2 = 1^2+(-r)^2 := row_norm _ _ _
  have hn : 0 ≤ d := norm_nonneg _
  have h₁ : 1 ≤ d := by nlinarith [sq_nonneg (-r)]
  have h₂ : |r| ≤ d := by nlinarith [sq_abs r]
  have hp := zero_lt_one.trans_le h₁
  refine ⟨1/d,-r/d,?_,?_,?_,fun v => ?_⟩
  · rw [abs_div,abs_one,abs_of_pos hp]; exact (div_le_one hp).mpr h₁
  · rw [abs_div,abs_neg,abs_of_pos hp]; exact (div_le_one hp).mpr h₂
  · apply le_antisymm
    · apply le_of_sq_le_sq _ zero_le_one
      rw [row_norm,div_pow,div_pow,← add_div,← hd,div_self (by positivity),one_pow]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [row_norm,div_pow,div_pow,← add_div,← hd,div_self (by positivity),one_pow]
  rw [row_inner,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,one_mul,
    neg_mul,← sub_eq_add_neg,abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) h₁).trans (hr v)

theorem NormalRow.turns (h : NormalRow P m η) (hη : 0 ≤ η) (hP : Split P) (hQ : Split Q)
    (hh : CoversRow Q m ε) (hs : η+ε < r) : turns P Q r := by
  obtain ⟨a,b,ha,hb,hn,hx⟩ := h.unit
  let x := singlePair m a b
  refine ⟨x,hn,lt_of_le_of_lt (add_le_add ?_ ?_) hs⟩
  · let v := dagger P x
    change ‖P v‖ ≤ η
    obtain hz|hz := (norm_nonneg (P v)).eq_or_lt
    · exact hz.symm.trans_le hη
    have hi : inner ℝ (x-P v) (P v) = 0 := hP.normal x v
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at hi
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [← sq,← sub_eq_zero.mp hi]
    exact (le_abs_self _).trans (hx v)
  obtain ⟨v,hv⟩ := hh a b ha hb
  exact (hQ.best x v).trans ((norm_sub_rev _ _).trans_le hv)

theorem fast_turn {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C₀ : U →L[ℝ] E} {v : U}
    (h : ‖C₀ v-singlePair m 1 0‖ ≤ η) (hk : 0 ≤ K) (hs : (K+1)*η < 1) :
    K*‖(C₀ v).snd‖ < ‖C₀ v‖ := by
  have h₀ := (WithLp.norm_snd_le _ _).trans h
  rw [slow_sub,singlePair,pt_snd,zero_smul,sub_zero] at h₀
  have h₁ := norm_le_norm_sub_add (singlePair m 1 0) (C₀ v)
  rw [norm_sub_rev] at h₁
  have hn : 1 ≤ ‖singlePair m 1 0‖ := le_of_sq_le_sq (by rw [row_norm]; norm_num)
    (norm_nonneg _)
  linarith only [h₁,hn,h,hs,mul_le_mul_of_nonneg_left h₀ hk]

end FoldManifolds

