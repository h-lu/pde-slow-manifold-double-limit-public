module
public import Solution.Height.Foot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative slow mean forces separation at the weakest order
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

theorem observed_slow_wave (hs : s ≤ p.h) (w : E) (hw : w.snd = flat b) (w' : E) :
    ‖lower p s (Q w'.snd)‖ ≤ ‖obs p s (w-w')‖ := by
  have hx := observed_components p s w w'
  refine le_trans ?_ hx.2
  rw [hw,← norm_neg]
  have hi := norm_Q_le (lower p s (flat b-w'.snd))
  rw [← lower_Q hs,Q_sub,Q_flat,zero_sub,show lower p s (-Q w'.snd) =
    -lower p s (Q w'.snd) from (lowerCL hs).map_neg _] at hi
  exact hi

theorem PreparedModel.separate_flat (q : PreparedModel p) :
    ∃ L > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ B, ∀ w ∈ singularSet (chosen p B r) pde (q.κ pde),
      ∀ a b, L*(-b) ≤ ‖obs p (-p.h) (flatPair a b-w)‖ := by
  obtain ⟨c,hc,hf,_⟩ := q.scalar_sign
  have hn := compositionLip_nonneg p q.b q.C q.l
  have hp : 0 < c+2*compositionLip p q.b q.C q.l := by positivity
  refine ⟨_,div_pos hc hp,?_⟩
  filter_upwards [q.feet] with r hr B w hw a b
  obtain ⟨v,hv⟩ := hr _ _ hw
  have hs : -p.h ≤ p.h := by linarith [q.domain.order]
  have hm := observed_slow hs (flatPair a b) w
  have hz := observed_slow_wave hs (flatPair a b) (b := b) rfl w
  rw [bMean,bMean,flatPair,pt_snd,flat_apply,ite_eq_left rfl,hv.attached] at hm
  rw [hv.attached] at hz
  have hl : c*(-bMean v) ≤ |p.R.f (aMean v,bMean v,0)| := by
    rcases le_total (bMean v) 0 with ht|ht
    · exact (hf _ hv.mean _ hv.slow ht).trans (le_abs_self _)
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le (neg_nonpos.mpr ht)).trans (abs_nonneg _)
  have hh := hl.trans ((q.domain.elliptic_mean hv.elliptic hv.region
    ⟨le_rfl,hs⟩ hv.slope).trans (mul_le_mul_of_nonneg_left hz (by positivity)))
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  unfold bMean at hh
  unfold flatPair at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hm) hc.le]

end FoldManifolds
