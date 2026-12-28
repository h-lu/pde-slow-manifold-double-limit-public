module
public import Solution.Initial.Tolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incompatibility of persistent proximity to equilibria with the curvature signal
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

def Samples (p : Data) (Y : Path) (y : X) (j : ℕ) (d η A : ℝ) :=
  ∀ σ ∈ Icc (1/2) 1, ∃ t ∈ Icc 0 1,
    ‖lower p (-p.h) ((Y t).snd-(Y 0).snd)‖ ≤ A*crest p j d^2 ∧
    ‖(Y t).snd-(y+(σ*d) • axis j)‖ ≤ η*crest p j d^2

theorem secondGap_bound {x'₀ : ℝ} (h₁ : |u-x'₀| ≤ c) (h₂ : |u-v| ≤ c) (h₃ : |u-s| ≤ c) :
    |secondGap x'₀ v s| ≤ 4*c := by
  unfold secondGap
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
  obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
  obtain ⟨h₃,h₃'⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem CurvatureTest.conflict (h : CurvatureTest p K b r c x y k n)
    (m : ForceJets p l K b C M) (hc : 0 < c) (A : ℝ) :
    ∃ η > 0, ∀ j ≥ n, ∀ d > 0, 2*d ≤ r → ∀ {Y : Path} {δ e : ℝ},
      K*‖(Y 0).fst-x‖ ≤ r →
      (∀ σ ∈ Icc (1/2) 1, oscillating (Y 0).fst y j d σ ∈ fieldRegion K b 0) →
      Samples p Y y j d η A → e ≤ η*crest p j d^2 → δ ≤ η*crest p j d^2 →
        ¬ Quiet p K b e δ Y := by
  have hr := rowScale_pos p k
  obtain ⟨τ,hτ,hτ'⟩ := ((show ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ from self_mem_nhdsWithin).and
    (tiny_mul (4*rowScale p k) hc)).exists
  obtain ⟨η,hη,hh⟩ := m.sample_tolerance hτ A
  refine ⟨η,hη,?_⟩
  intro j hj d hd hd' Y δ e hy hw hs he hδ hq
  have hl := h j hj d hd hd' _ hy hw
  let f := fun σ => perturbation p (Y 0).fst y j d σ
  have ht (σ) (hσ : σ ∈ Icc (1/2) 1) :
      |scalarMode p (atField p p.R.f e (Y 0)) k-scalarMode p (f σ) k| ≤
        rowScale p k*(τ*crest p j d^2) := by
    obtain ⟨t,ht,hu,hv⟩ := hs σ hσ
    have hi := hh hq (sq_nonneg _) hδ he t ht hu _ (hw _ hσ) rfl hv
    exact (weakInput_read m.order (m.field_reg (hq.region _ (left_mem_Icc.mpr zero_le_one)))
      (m.field_reg (hw _ hσ)) k).trans (mul_le_mul_of_nonneg_left hi hr.le)
  have hz (σ) (hσ : σ ∈ Icc (1/2) 1) : Continuous (f σ) := m.sample_cont (hw _ hσ)
  change _ ≤ |scalarMode p (gapFunction (f 1) (f (3/4)) (f (1/2))) k| at hl
  rw [scalarMode_gap m.length (hz _ (by norm_num)) (hz _ (by norm_num)) (hz _ (by norm_num))] at hl
  have hb := hl.trans (secondGap_bound (ht 1 (by norm_num)) (ht (3/4) (by norm_num))
    (ht (1/2) (by norm_num)))
  linarith only [hb,mul_lt_mul_of_pos_right hτ' (sq_pos_of_pos (crest_pos p j hd))]

end FoldManifolds

