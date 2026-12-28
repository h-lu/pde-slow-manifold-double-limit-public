module
public import Solution.Inlet.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliptic control of the mean residual at negative observation order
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
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem Elliptic.residual_rows (h : Elliptic p pde x y) (hs : s ≤ p.h) (a : ℝ) :
    let f := lower p s (composeX p p.R.f 0 (pt x y)-flat a)
    |a| ≤ ‖f‖ ∧ μ p 1*‖lower p s (Q x)‖ ≤ ‖f‖ := by
  have he (j) : composeX p p.R.f 0 (pt x y) j = μ p j*x j := by
    rw [composeX,pack_apply h.2.2.1.1,h.2.2.2,force,ite_eq_left (show keeps pde j from Or.inl rfl)]
  constructor
  · refine le_trans ?_ (coord_le _ 0)
    simp [lower_coord p hs,he]
  · rw [← Real.norm_of_nonneg (μ_nonneg p 1),← norm_smul]
    refine norm_le_of_coords (fun j => ?_)
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_coord p hs,Q_apply,
      lp.coeFn_sub,Pi.sub_apply,flat_apply,he]
    by_cases hj : j = 0
    · subst j; simp
    rw [ite_eq_right hj,ite_eq_right hj,sub_zero,abs_mul,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg (μ_nonneg _ _),abs_of_nonneg (μ_nonneg _ _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (μ_mono p (show 1 ≤ j by omega)) (abs_nonneg _)) (abs_nonneg _)

theorem fieldRegion.flat (hk : 0 ≤ K) (hw : w ∈ fieldRegion K b e) :
    flatPair (aMean w) (bMean w) ∈ fieldRegion K b e := by
  have hh (x : X) : ‖FoldManifolds.flat (x 0)‖ ≤ ‖x‖ := by
    rw [norm_flat]; exact coord_le _ _
  exact ⟨(mul_le_mul_of_nonneg_left (hh w.fst) hk).trans_lt hw.1,
    (mul_le_mul_of_nonneg_left (hh w.snd) hk).trans_lt hw.2.1,hw.2.2⟩

theorem ForceJets.elliptic_mean (m : ForceJets p l K b C M)
    (h : Elliptic p pde w.fst w.snd) (hw : w ∈ fieldRegion K b 0)
    (hs : s ∈ Icc (-p.h) p.h)
    (hm : |fu p.R (aMean w,bMean w,0)| + partialCost p l b C * waveSize w ≤ μ p 1/2) :
    |p.R.f (aMean w,bMean w,0)| ≤ 2*compositionLip p b C l * ‖lower p s (Q w.snd)‖ := by
  have hf := fieldRegion.flat (zero_le_one.trans m.alg.1) hw
  have hi := m.linearize_pair hf hw hf (wave_bound w)
    (by rw [sub_self,norm_zero]; exact waveSize_nn _) hs
  let F := composeX p p.R.f 0 w-flat (p.R.f (aMean w,bMean w,0))
  let f := fu p.R (aMean w,bMean w,0)
  have hx : w.fst-(flatPair (aMean w) (bMean w)).fst = Q w.fst := by rw [Q,P_one]; rfl
  have hy : w.snd-(flatPair (aMean w) (bMean w)).snd = Q w.snd := by rw [Q,P_one]; rfl
  rw [hx,hy,flatPair,composeX_flat m.order m.length,lower_sub p hs.2,lower_smul hs.2] at hi
  have ht := norm_le_norm_sub_add (lower p s F) (f • lower p s (Q w.fst))
  have hf' := (ht.trans (add_le_add hi le_rfl))
  rw [norm_smul,Real.norm_eq_abs] at hf'
  have h₁ : ‖lower p s F‖ ≤ μ p 1/2*‖lower p s (Q w.fst)‖+
      compositionLip p b C l*‖lower p s (Q w.snd)‖ := by
    unfold f at hf'
    linarith only [hf',mul_le_mul_of_nonneg_right hm (norm_nonneg (lower p s (Q w.fst)))]
  have h₂ : |p.R.f (aMean w,bMean w,0)| ≤ ‖lower p s F‖ ∧
      μ p 1*‖lower p s (Q w.fst)‖ ≤ ‖lower p s F‖ := h.residual_rows hs.2 _
  linarith only [h₁,h₂.1,h₂.2]

end FoldManifolds

