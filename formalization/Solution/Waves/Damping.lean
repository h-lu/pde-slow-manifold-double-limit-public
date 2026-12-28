module
public import Solution.Waves.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity and sharp damping of the slow coordinate of a free wave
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

def attenuation (e L s : ℝ) := Real.exp (-(e*L)*s)

theorem attenuation_pos (e L s) : 0 < attenuation e L s := Real.exp_pos _

structure WaveLine (W₀ : WaveMatrix) (e L τ T C R H : ℝ) (φ ψ : ℝ → ℝ) : Prop
    extends WaveEq W₀ e L τ T φ ψ, ModeCone W₀ e L τ T C R H where
  init : |φ τ| ≤ R
  unit : ψ τ = 1

namespace WaveLine
variable (g : WaveLine W₀ e L τ T C R H φ ψ)
include g

theorem trapped (ht : t ∈ Icc τ T) (hy : ∀ s ∈ Icc τ t, 0 ≤ ψ s) : |φ t| ≤ R*ψ t :=
  g.on_prefix g.toWaveEq (by rw [g.unit,mul_one]; exact g.init) ht hy

theorem lower_prefix (ht : t ∈ Icc τ T) (hy : ∀ s ∈ Icc τ t, 0 ≤ ψ s) :
    attenuation e (L+H) (t-τ) ≤ ψ t := by
  have h := gronwall_of_deriv (k := -(e*(L+H))) (g.snd.neg.mono (Icc_subset_Icc_right ht.2))
    (t := t) (fun s hs => by
      have hi := Ioo_subset_Ioo_right ht.2 hs
      have hu := Ioo_subset_Icc_self hi
      have hv := Ioo_subset_Icc_self hs
      have hx := g.slow_bound hu (hy _ hv) (g.trapped hu fun _ hw =>
        hy _ (Icc_subset_Icc_right hv.2 hw))
      refine ⟨_,?_,(g.ode _ hi).2.neg⟩
      rw [Pi.neg_apply,WaveMatrix.slow]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 g.rate.le])
    (right_mem_Icc.mpr ht.1)
  rw [Pi.neg_apply,Pi.neg_apply,g.unit,mul_neg_one,neg_le_neg_iff] at h
  exact h

theorem pos (ht : t ∈ Icc τ T) : 0 < ψ t := by
  by_contra! hf
  obtain ⟨s,hs,hs'⟩ := exists_first (g.snd.neg.mono (Icc_subset_Icc_right ht.2))
    (by rw [Pi.neg_apply,g.unit]; norm_num : (-ψ) τ < 0) (neg_nonneg.mpr hf) ht.1
  have hz : ψ s = 0 := neg_eq_zero.mp hs'.2.1
  refine (attenuation_pos e (L+H) (s-τ)).not_ge ((g.lower_prefix
    ⟨hs.1.le,hs.2.trans ht.2⟩ ?_).trans hz.le)
  intro u hu
  rcases hu.2.eq_or_lt with rfl|hi
  · exact hz.ge
  exact (neg_neg_iff_pos.mp (hs'.2.2 _ ⟨hu.1,hi⟩)).le

theorem ratio (ht : t ∈ Icc τ T) : |φ t| ≤ R*ψ t :=
  g.trapped ht fun _ hs => (g.pos (Icc_subset_Icc_right ht.2 hs)).le

theorem lower (ht : t ∈ Icc τ T) : attenuation e (L+H) (t-τ) ≤ ψ t :=
  g.lower_prefix ht fun _ hs => (g.pos (Icc_subset_Icc_right ht.2 hs)).le

theorem upper (ht : t ∈ Icc τ T) : ψ t ≤ attenuation e (L-H) (t-τ) := by
  have h := gronwall_of_deriv (k := -(e*(L-H))) g.snd (t := t) (fun s hs => by
    have hu := Ioo_subset_Icc_self hs
    have hx := g.slow_bound hu (g.pos hu).le (g.ratio hu)
    refine ⟨_,?_,(g.ode _ hs).2⟩
    rw [WaveMatrix.slow]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 g.rate.le]) ht
  rw [g.unit,mul_one] at h
  exact h

theorem uniform (ht : t ∈ Icc τ T) (hb : e*(t-τ) ≤ B) :
    Real.exp (-(B*H))*attenuation e L (t-τ) ≤ ψ t ∧
      ψ t ≤ Real.exp (B*H)*attenuation e L (t-τ) := by
  have hv := mul_le_mul_of_nonneg_right hb g.height.le
  constructor
  · refine le_trans ?_ (g.lower ht)
    rw [attenuation,attenuation,← Real.exp_add,Real.exp_le_exp]; linarith only [hv]
  refine le_trans (g.upper ht) ?_
  rw [attenuation,attenuation,← Real.exp_add,Real.exp_le_exp]; linarith only [hv]

end WaveLine

end FoldManifolds

