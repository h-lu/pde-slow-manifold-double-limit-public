module
public import Solution.Frequency.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed-parameter and last-entry high frequencies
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

theorem spacing_tendsto : Tendsto spacing atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem fixed_frequency (he : e ∈ Ioc 0 1) :
    HighSequence atTop (fun _ : ℕ => e) id :=
  ⟨tendsto_id,Eventually.of_forall (fun _ => he),
    by simpa only [id_eq,mul_zero] using spacing_tendsto.const_mul (e⁻¹^4)⟩

theorem entry_frequency (hB : 1 ≤ p.B) :
    HighSequence (𝓝[>] 0) id (fun e => J p e-1) := by
  have hJ := J_tendsto p (zero_lt_one.trans_le hB)
  have hg : Tendsto (fun e => J p e-1) (𝓝[>] 0) atTop := by
    apply Filter.tendsto_atTop.2
    intro n
    filter_upwards [hJ.eventually (eventually_ge_atTop (n+1))] with e he
    omega
  refine ⟨hg,Ioc_mem_nhdsGT one_pos,?_⟩
  have hh := (inverse_power_exp 4).const_mul 2
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => mul_nonneg (by positivity) (by unfold spacing; positivity)
  filter_upwards [self_mem_nhdsWithin,hJ.eventually (eventually_ge_atTop 2)] with e he hj
  have he' : 0 < e := he
  have h₀ : 0 < ((J p e-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : Real.exp e⁻¹ ≤ 2*((J p e-1:ℕ):ℝ) := by
    refine (Real.exp_le_exp.mpr (show e⁻¹ ≤ p.B/e by
      rw [← one_div]; exact div_le_div_of_nonneg_right hB he'.le)).trans ((J_lower p e).trans ?_)
    exact_mod_cast (show J p e ≤ 2*(J p e-1) by omega)
  have hx : spacing (J p e-1) ≤ 2*Real.exp (-e⁻¹) := by
    rw [spacing,Real.exp_neg,← div_eq_mul_inv,← one_div,div_le_div_iff₀ h₀ (Real.exp_pos _),one_mul]
    exact hi
  simpa only [mul_left_comm _ (2:ℝ),id_eq] using
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ e⁻¹^4)

namespace HighSequence
variable (h : HighSequence f₁ ε₁ ν)
include h

theorem cast : Tendsto (fun x => (ν x:ℝ)) f₁ atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

theorem little (c : ℝ) (hs : 0 < σ) :
    ∀ᶠ x in f₁, c*(ε₁ x)⁻¹ ≤ σ*ν x := by
  have ht := h.scale.const_mul |c|
  rw [mul_zero] at ht
  filter_upwards [h.rate,h.large.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_le_nhds hs)] with x he hj hx
  have he₁ := one_le_inv₀ he.1 |>.mpr he.2
  have he₂ := inv_pos.mpr he.1
  have hx' := mul_le_mul (le_abs_self c) (le_self_pow₀ he₁ (by decide : 4 ≠ 0))
    he₂.le (abs_nonneg _)
  rw [spacing,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hj)] at hx
  exact hx'.trans hx

theorem reciprocal : Subexp f₁ ν (fun x => (ε₁ x)⁻¹) := by
  intro σ hs
  filter_upwards [h.rate,h.little 1 hs] with x he hx
  rw [abs_of_pos (inv_pos.mpr he.1)]
  linarith only [hx,show σ*(ν x:ℝ)+1 ≤ sizeCap σ (ν x) from Real.add_one_le_exp _]

theorem exponential (c : ℝ) : Subexp f₁ ν (fun x => Real.exp (c/ε₁ x)) := by
  intro σ hs
  filter_upwards [h.little c hs] with x hx
  rw [abs_of_pos (Real.exp_pos _),div_eq_mul_inv]
  exact Real.exp_le_exp.mpr hx

theorem frequency_rate (hL : 0 < p.L) :
    Tendsto (fun x => fastRate p (ε₁ x) (ν x)) f₁ atTop := by
  refine tendsto_atTop_mono' _ ?_
    ((h.cast.atTop_mul_const (μ_pos p hL Nat.one_pos)).atTop_div_const
      (by norm_num : (0:ℝ) < 16))
  filter_upwards [h.rate,h.little 1 one_pos] with x he hx
  rw [one_mul,inv_le_iff_one_le_mul₀ he.1] at hx
  rw [fastRate,μ_eq_mul_sq p (ν x)]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right hx
      (mul_nonneg (Nat.cast_nonneg (ν x) (α := ℝ)) (μ_nonneg p 1))]) (by norm_num)

theorem tests (hs : Sections p) (hL : 0 < p.L) (C D₀ : ℝ) :
    ∃ L B : ℝ, 0 < L ∧ 0 < B ∧ ∀ᶠ x in f₁, TestRange p C D₀ L B (ε₁ x) (ν x) := by
  obtain ⟨L,B,hl,hb,hx⟩ := hs.test_range hL C D₀
  have hd := h.frequency_rate hL
  have hv := h.scale.const_mul (2*B*testCost p C D₀ L)
  rw [mul_zero] at hv
  refine ⟨L,B,hl,hb,?_⟩
  filter_upwards [h.large.eventually hx,h.rate,h.large.eventually (eventually_ge_atTop 4),
    hd.eventually (eventually_ge_atTop (normalCap p C)),hd.eventually (eventually_ge_atTop 1),
    hv.eventually (eventually_le_nhds one_pos)] with x ht he hj hr hr' hv'
  apply ht _ ⟨hL,he,hj,hr,hr'⟩
  rw [mul_comm ((ε₁ x)⁻¹^4),← mul_assoc,inv_pow,← div_eq_mul_inv,div_le_iff₀
    (pow_pos he.1 _),one_mul] at hv'
  exact hv'

end HighSequence

end FoldManifolds
