module
public import Solution.Initial.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resonant frequency and admissible errors for a fixed probe
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

namespace InitialWave
variable (v : InitialWave q R₀)

def x := baseField p (q.κ pde) v.label
def y := atBase p v.label
def z (j : ℕ) := displaced v.label j v.amplitude
def strength := v.amplitude^2/5^p.h
def samplesCost := 1+1/v.amplitude

theorem strength_pos : 0 < v.strength := by have := v.positive; unfold strength; positivity

theorem room_pos : 0 < v.room := (by have := v.positive; linarith [v.step])

theorem label_mem (j : ℕ) : v.z j ∈ ballN pde (R₀/2) := by
  refine ⟨clip_pde _,(norm_le_norm_sub_add _ v.label).trans_lt ?_⟩
  rw [z,displaced_norm _ _ v.positive.le]
  linarith only [v.base.2,v.small]

theorem finite : P 3 v.y = v.y := by
  rw [y,atBase,vOf,P_add,P_flat,← ext_clip,v.base.1]

theorem mix (hw : w ∈ fieldRegion q.K q.b e) (hσ : σ ∈ Icc (1/2) 1) (j : ℕ) :
    oscillating w.fst v.y j v.amplitude σ ∈ fieldRegion q.K q.b 0 := by
  refine ⟨hw.1,?_,(q.domain.erase_e hw).2.2⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans q.domain.alg.1))
    q.domain.margin
  rw [oscillating,pt_snd,y,atBase,vOf]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_axis,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos v.positive,
    abs_of_nonneg (by linarith [hσ.1] : 0 ≤ σ),norm_flat,abs_of_pos q.domain.entry,norm_ext]
  linarith only [v.base.2,v.radius.2,v.radius.1,v.small,q.domain.entry,
    mul_le_of_le_one_left v.positive.le hσ.2]

theorem close_start (hj : ‖w.fst-baseField p (q.κ pde) (v.z j)‖ ≤ A*e)
    (he : q.K*A*e < v.room/2) : q.K*‖w.fst-v.x‖ ≤ v.room := by
  have hh := mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub w.fst
    (baseField p (q.κ pde) (v.z j)) v.x).trans (add_le_add hj le_rfl))
      (zero_le_one.trans q.domain.alg.1)
  have hl : q.K*‖baseField p (q.κ pde) (v.z j)-v.x‖ < v.room/2 := v.close j
  linarith only [hl,he,hh]

theorem samples (h : MovingFields p pde q.l q.K q.b q.C e u r a Y) (hu : 1 ≤ u)
    (hi : (Y 0).snd = atBase p (v.z j)) (hj : 0 < j) (hμ : 1 ≤ e*μ p j)
    (he : coolingPrice p q.l q.b q.C v.y*e ≤ min η 1*crest p j v.amplitude^2) :
    Samples p Y v.y j v.amplitude η v.samplesCost := by
  rw [z,displaced_base _ _ hj] at hi
  intro σ hσ
  obtain ⟨t,ht,ht'⟩ := cooling_time hμ hσ
  have hv := (h.cooling q.domain hu v.finite hi ht ht').trans he
  refine ⟨t,ht,?_,hv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩
  rw [hi]
  exact slow_sample_distance q.domain.order v.positive hσ (hv.trans
    (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)))

end InitialWave

end FoldManifolds
