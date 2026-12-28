module
public import Solution.Initial.Change
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform smallness of the observed changes under a small residual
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

theorem interpolation_tolerance (hL : 0 ≤ L) (hH : 0 ≤ H) (hτ : 0 < τ) (A : ℝ) :
    ∃ T, L+1 ≤ T/2 ∧ ∃ η > 0, ∀ b ≥ 0, ∀ δ e a : ℝ, δ ≤ η*b → e ≤ η*b →
      a ≤ η*b → ∀ x, T/2*x ≤ (T^2+2*T)*δ+L*(A*b) →
        3*δ+H*e+L*a+(1+L)*x ≤ τ*b := by
  obtain ⟨ζ,hζ,hζ'⟩ := ((show ∀ᶠ ζ : ℝ in 𝓝[>] 0, 0 < ζ from self_mem_nhdsWithin).and
    (tiny_mul (1+L) (half_pos hτ))).exists
  obtain ⟨T,hT⟩ := exists_gt (max (2*(L+1)) (2*(L*A+1)/ζ))
  have h₁ := (le_max_left _ _).trans_lt hT
  have h₂ := (div_lt_iff₀ hζ).mp ((le_max_right _ _).trans_lt hT)
  have hp : 0 < T := by linarith
  obtain ⟨η,hη,hη',hη₀⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
    ((tiny_mul (T^2+2*T) one_pos).and (tiny_mul (3+H+L) (half_pos hτ)))).exists
  refine ⟨T,by linarith,η,hη,fun b hb δ e a hδ he ha x hx => ?_⟩
  have h₃ : x ≤ ζ*b := by
    apply (mul_le_mul_iff_right₀ (half_pos hp)).mp
    linarith only [hx,mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ T^2+2*T),
      mul_le_mul_of_nonneg_right hη'.le hb,mul_le_mul_of_nonneg_right h₂.le hb]
  linarith only [hδ,mul_le_mul_of_nonneg_left he hH,mul_le_mul_of_nonneg_left ha hL,
    mul_le_mul_of_nonneg_right hη₀.le hb,mul_le_mul_of_nonneg_right hζ'.le hb,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+L)]

theorem ForceJets.sample_tolerance (m : ForceJets p l K b C M) (hτ : 0 < τ) (A : ℝ) :
    ∃ η > 0, ∀ {e δ B : ℝ} {Y : Path}, Quiet p K b e δ Y → 0 ≤ B →
      δ ≤ η*B → e ≤ η*B → ∀ t ∈ Icc 0 1, ‖lower p (-p.h) ((Y t).snd-(Y 0).snd)‖ ≤ A*B →
      ∀ w ∈ fieldRegion K b 0, w.fst = (Y 0).fst → ‖(Y t).snd-w.snd‖ ≤ η*B →
        ‖resolvent p (weakInput p e (Y 0)-weakInput p 0 w)‖ ≤ τ*B := by
  obtain ⟨T,hT,η,hη,hh⟩ := interpolation_tolerance (compositionLip_nonneg p b C l)
    (show 0 ≤ compositionBound p b C l from Real.sqrt_nonneg _) hτ A
  refine ⟨η,hη,fun {e δ B Y} h hB hδ he t ht hl w hw hw' hz => ?_⟩
  exact (h.sample m ht hw hw' hz).trans (hh B hB _ _ _ hδ he le_rfl _
    (h.movement m ht hl hT))

def rowScale (p : Data) (k : ℕ) := (FoldManifolds.q p k)*(waveWeight p k)⁻¹

theorem rowScale_pos (p : Data) (k : ℕ) : 0 < rowScale p k :=
  mul_pos (q_pos _ _) (inv_pos.mpr (waveWeight_pos _ _))

theorem weakInput_row (hh : 1/2 < p.h) (hw : Regular p e w) (k : ℕ) :
    rowScale p k*resolvent p (weakInput p e w) k = scalarMode p (atField p p.R.f e w) k := by
  have hi : (FoldManifolds.q p k)^((-p.h-p.h)/2) = waveWeight p k * waveWeight p k := by
    rw [waveWeight,← Real.rpow_add (q_pos _ _)]
    congr 1
    ring
  rw [rowScale,resolvent_row,weakInput,lower_coord p (by linarith : -p.h ≤ p.h),
    hi,composeX,pack_apply hw.1,← mode_scalar]
  change _ = waveWeight p k*_
  have h₁ := waveWeight_pos p k
  have := q_pos p k
  field_simp

theorem weakInput_read (hh : 1/2 < p.h) (hw : Regular p e w) (hv : Regular p 0 w')
    (k : ℕ) :
    |scalarMode p (atField p p.R.f e w) k-scalarMode p (atField p p.R.f 0 w') k| ≤
      rowScale p k*‖resolvent p (weakInput p e w-weakInput p 0 w')‖ := by
  rw [← weakInput_row hh hw,← weakInput_row hh hv,← mul_sub,abs_mul,
    abs_of_pos (rowScale_pos p k)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (coord_le _ k)) (rowScale_pos p k).le
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply]

end FoldManifolds
