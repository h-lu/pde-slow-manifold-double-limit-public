module
public import Solution.Frequency.Observation
public import Solution.Germ.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed-parameter observation interval at arbitrary positive time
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

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

structure RawScale (p : Data) (l : ℕ) (b C M N D₀ H L B e σ : ℝ) (j : ℕ)
    (U η ε u T r D₂ θ : ℝ) (A : ℝ → ℝ) : Prop
    extends TurnSample p l b C M N D₀ H L B e σ j U η ε 0 u where
  reference : u ∈ Ioo 0 T
  later : u+ε ≤ T
  small_radius : ε ≤ r
  radius : ε ≤ 2*p.r
  support : ε ≤ p.d
  band : ∀ t ∈ Icc 0 T, |A t|+ε ≤ p.d
  slip : D₂ ≤ U^8
  loss : turnLoss U η < θ

theorem WaveReserve.scales (h : WaveReserve p l K b C M e 0 s T δ₀ A)
    (hs : Sections p) (hp : 0 < p.r) (hu : u ∈ Ioc 0 s)
    (hr : 0 < r) (hθ : 0 < θ) (D₂ N D₀ H : ℝ) :
    ∀ᶠ j in atTop, ∃ L B σ U η ε, RawScale p l b C M N D₀ H L B e σ j U η ε u T r D₂ θ A := by
  let σ := e*(u-0)*μ p 1/1024
  have hσ : 0 < σ := by
    have := h.small.1
    have := μ_pos p h.length Nat.one_pos
    have := hu.1
    unfold σ; rw [sub_zero]; positivity
  let ε := min (min 1 δ₀) (min r (2*p.r))
  have he : ε ∈ Ioc 0 1 :=
    ⟨lt_min (lt_min one_pos h.gap) (lt_min hr (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _)⟩
  have hd : ε ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hj := fixed_frequency (show e ∈ Ioc 0 1 from ⟨h.small.1,h.one⟩)
  obtain ⟨L,B,hg⟩ := hj.prepare h.toForceJets hs N D₀ H hσ he
  have ht : u+ε ≤ T := (add_le_add hu.2 hd).trans h.later
  filter_upwards [hg,(hj.scalar D₂).bound hσ,(hj.turn_loss hσ).eventually
    (eventually_lt_nhds hθ)] with j hj' hD hl
  have hs' := hj'.sample (τ := 0) (u := u) (by unfold σ; linarith)
  have ha (t) (ht : t ∈ Icc 0 T) := (add_le_add_right hd |A t|).trans (h.room _ ht)
  exact ⟨L,B,σ,_,_,ε,hs',⟨hu.1,(lt_add_of_pos_right u he.1).trans_le ht⟩,ht,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
    (le_add_of_nonneg_left (abs_nonneg _)).trans (ha 0 (left_mem_Icc.mpr h.endTime.1)),
    ha,hD.trans (le_self_pow₀ hj'.cap (by decide)),hl⟩

theorem mode_smul_norm (a : ℝ) (ha : 0 ≤ a) (j : ℕ) : ‖a • modeLabel j‖ = a := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,modeLabel_norm,mul_one]

theorem mode_clip (a : ℝ) (hi : 0 < i) (hk : keeps n i) :
    clip n (a • modeLabel i) = a • modeLabel i := by
  change clipCL _ _ = _
  rw [map_smul,clipCL_apply,modeLabel_keep hi hk]

theorem mode_omitted (a : ℝ) (hi : 0 < i) (hk : ¬keeps n i) :
    clip n (a • modeLabel i) = 0 := by
  change clipCL _ _ = _
  rw [map_smul,clipCL_apply]
  have he : clip n (modeLabel i) = 0 := by
    apply extLI.injective
    rw [extLI_apply,extLI_apply,ext_zero,ext_clip,modeLabel_ext hi]
    refine eq_of_coords fun j => ?_
    by_cases hj : j = i
    · rw [hj,P_apply,ite_eq_right hk]; rfl
    rw [P_apply]; split <;> simp [hj]
  rw [he,smul_zero]

end FoldManifolds
