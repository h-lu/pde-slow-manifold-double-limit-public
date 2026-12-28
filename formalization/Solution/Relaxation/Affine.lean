module
public import Solution.Relaxation.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The local affine alternative yields a spatially smoother slow multiplier
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {U V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

theorem FieldBox.extra (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hw : FieldBox K b e w) (hf : ScalarBudget l b C F) (hl : p.h+1 ≤ l)
    (hx : RowSmooth p D₀ w.fst) (hy : RowSmooth p D₀ w.snd) :
    ExtraOrder p (smoothCost p C D₀ l) (composeX p F e w) := by
  let f := fun n => evalPoly p (Finset.range n) F e (coeff p w.fst) (coeff p w.snd)
  have ht (j : ℕ) : Tendsto (fun n => scalarMode p (f n) j) atTop
      (𝓝 (scalarMode p (atField p F e w) j)) := by
    refine scalarMode_limit hL (fun n => evalPoly_continuous hf (hw.polys ha _))
      (fun n s hs => hf.value ((hw.polys ha _).mem hs)) ?_ j
    intro s _
    exact (hf.2 _ (hw.mem ha s)).1.continuousAt.tendsto.comp
      ((hasSum_field p hh hL w.fst s).tendsto_sum_nat.prodMk_nhds
        ((hasSum_field p hh hL w.snd s).tendsto_sum_nat.prodMk_nhds tendsto_const_nhds))
  have hm (S : Finset ℕ) : sumEnergy p (p.h+1) S (coeff p w.fst) (coeff p w.snd) ≤
      2*(D₀*‖firstWeights p‖)^2 := by
    rw [sumEnergy_eq,two_mul]
    exact add_le_add (hx.energy hL _) (hy.energy hL _)
  have hi := (hw.mode_bound hh hL ha hf (by linarith) le_rfl).1
  intro S
  apply Real.le_sqrt_of_sq_le
  rw [weighted_norm,show coeff p (composeX p F e w) = scalarMode p (atField p F e w)
    from funext (coeff_composeX hi)]
  exact le_of_tendsto (energySum_limit p ht _ _) (Eventually.of_forall fun n =>
    evalPoly_cost hL hf (hw.polys ha _) ⟨by linarith,hl⟩ (hm _) S)

theorem AffinePatch.scalar (h : AffinePatch p r)
    (hf : ScalarBudget l b C p.R.f) (ha : |a-ub p| < r) (ha' : |a| ≤ b)
    (hb : |p.b| ≤ b) (hv : |v| ≤ b) (hu : |u| ≤ b) (hv' : |v-p.b| < r)
    (hu' : |u-p.b| < r) :
    p.R.f (a,v,0)-p.R.f (a,u,0) = (v-u)*partialScalar p.R.f eV (a,p.b,0) := by
  let I := ball p.b r ∩ closedBall (0:ℝ) b
  have hc : Convex ℝ I := (convex_ball _ _).inter (convex_closedBall _ _)
  have hr : 0 < r := (abs_nonneg _).trans_lt ha
  have h₀ : p.b ∈ I := ⟨mem_ball_self hr,by simpa using hb⟩
  have h₁ : v ∈ I := ⟨by simpa [Real.dist_eq] using hv',by simpa using hv⟩
  have h₂ : u ∈ I := ⟨by simpa [Real.dist_eq] using hu',by simpa using hu⟩
  let f : ℝ → ℝ := fun z => p.R.f (a,z,0)
  have hs (z) (hz : z ∈ I) : ContDiffAt ℝ ∞ p.R.f (a,z,0) := by
    have hi : |z| ≤ b := by simpa using hz.2
    exact (hf.2 _ (by simp only [mem_closedBall,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,
      max_le_iff,abs_zero]; exact ⟨ha',hi,(abs_nonneg _).trans hb⟩)).1
  have hs' (z) (hz : z ∈ I) : ContDiffAt ℝ ∞ f z :=
    (hs _ hz).comp z (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hd (z) (hz : z ∈ I) : deriv f z = partialScalar p.R.f eV (a,p.b,0) := by
    have hv := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
      (fun y hy => ((hs' y hy).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero)
      (C := 0) (fun y hy => by
        have he : deriv (deriv f) y = 0 := by
          simpa only [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
            iteratedDeriv_zero,f] using h a y ha (by simpa [Real.dist_eq] using hy.1)
        rw [he,norm_zero]) hc h₀ hz
    rw [zero_mul] at hv
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hv)).trans (hasDerivAt_fast_v (hs _ h₀)).deriv
  let d := partialScalar p.R.f eV (a,p.b,0)
  have hy (z) (hz : z ∈ I) : HasDerivAt (fun z => f z-z*d) 0 z := by
    have hh := ((hs' _ hz).differentiableAt (by simp)).hasDerivAt
    rw [hd z hz] at hh
    simpa only [one_mul,d,sub_self] using! hh.fun_sub ((hasDerivAt_id' z).mul_const d)
  have hi := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hy _ hz).differentiableAt) (C := 0)
    (fun z hz => by rw [(hy _ hz).deriv,norm_zero]) hc h₂ h₁
  rw [zero_mul] at hi
  have hj := sub_eq_zero.mp (norm_le_zero_iff.mp hi)
  change f v-f u = (v-u)*d
  linarith


end FoldManifolds
