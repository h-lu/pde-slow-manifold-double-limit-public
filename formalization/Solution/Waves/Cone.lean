module
public import Solution.Waves.Diagonal
public import Solution.Tangent.Hits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An invariant cone for a single spatial frequency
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

theorem nonpos_of_deriv_on_positive (hc : ContinuousOn φ (Icc τ T)) (h₀ : φ τ ≤ 0)
    (hd : ∀ t ∈ Ioo τ T, 0 < φ t → ∃ s ≤ 0, HasDerivAt φ s t)
    (ht : t ∈ Icc τ T) : φ t ≤ 0 := by
  let U := {s | s ∈ Icc τ t ∧ φ s ≤ 0}
  have hu : IsClosed U := isClosed_Icc.isClosed_le (hc.mono (Icc_subset_Icc_right ht.2))
    (continuousOn_const (c := 0))
  have hv : IsCompact U := isCompact_Icc.of_isClosed_subset hu fun _ hs => hs.1
  obtain ⟨s,hs,hh⟩ := hv.exists_isGreatest ⟨τ,left_mem_Icc.mpr ht.1,h₀⟩
  refine (le_of_nonpos_deriv (hc.mono (Icc_subset_Icc hs.1.1 ht.2)) ?_
    (right_mem_Icc.mpr hs.1.2)).trans hs.2
  intro u huu
  have h := hs.1.1.trans_lt huu.1
  exact hd u ⟨h,huu.2.trans_le ht.2⟩ (lt_of_not_ge fun hz =>
    huu.1.not_ge (hh (show u ∈ U from ⟨⟨h.le,huu.2.le⟩,hz⟩)))

structure WaveCap (W₀ : WaveMatrix) (τ T C : ℝ) : Prop where
  positive : 0 < C
  bound : ∀ t ∈ Icc τ T, |W₀.a t| ≤ C ∧ |W₀.b t| ≤ C ∧
    |W₀.c t| ≤ C ∧ |W₀.d t| ≤ C

structure ModeCone (W₀ : WaveMatrix) (e L τ T C R H : ℝ) : Prop extends WaveCap W₀ τ T C where
  rate : 0 < e
  freq : 0 < L
  width : 0 < R
  source : 4*C ≤ R*L
  weak : C*(R+1) ≤ H
  stiff : e*(L+H) ≤ L/4
  slope : ∀ t ∈ Icc τ T, W₀.a t ≤ L/4

namespace ModeCone
variable (h : ModeCone W₀ e L τ T C R H)
include h

theorem height : 0 < H := (mul_pos h.positive (add_pos h.width one_pos)).trans_le h.weak

theorem boundary (ht : t ∈ Icc τ T) (hσ : |σ| = 1) (hv : 0 ≤ r) (hx : R*r ≤ σ*a) :
    σ*W₀.fast L t a r - R*W₀.slow e L t a r ≤ 0 := by
  have hr := h.width
  have he := h.rate
  have hL := h.freq
  have hc := h.positive
  have hp := (mul_nonneg hr.le hv).trans hx
  have ha : |a| = σ*a := by rw [← abs_of_nonneg hp,abs_mul,hσ,one_mul]
  obtain ⟨_,hb,hc',hd⟩ := h.bound t ht
  have hb' : σ*W₀.b t ≤ C := (le_abs_self _).trans (by rw [abs_mul,hσ,one_mul]; exact hb)
  have hg : -(W₀.c t*a) ≤ C*(σ*a) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,ha]
    exact mul_le_mul_of_nonneg_right hc' hp
  have hk := mul_le_mul_of_nonneg_left (add_le_add hg
    (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hd) hv)) (mul_pos hr he).le
  have hi : R*e*C ≤ L/4 := by
    have hm := h.weak
    linarith only [h.stiff,mul_le_mul_of_nonneg_left hm he.le,mul_pos he hL,mul_pos he hc]
  have hj : e*(L+C) ≤ L/4 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ L) he.le) h.stiff
    linarith only [h.weak,mul_pos hr hc]
  unfold WaveMatrix.fast WaveMatrix.slow
  linarith only [hk,mul_le_mul_of_nonneg_right hb' hv,
    mul_le_mul_of_nonneg_right (h.slope _ ht) hp,mul_le_mul_of_nonneg_right hi hp,
    mul_le_mul_of_nonneg_right hj (mul_nonneg hr.le hv),mul_le_mul_of_nonneg_left hx hL.le,
    mul_le_mul_of_nonneg_right h.source hv]

theorem on_prefix (g : WaveEq W₀ e L τ T φ ψ) (hx : |φ τ| ≤ R*ψ τ)
    (ht : t ∈ Icc τ T) (hy : ∀ s ∈ Icc τ t, 0 ≤ ψ s) : |φ t| ≤ R*ψ t := by
  have hsign (σ : ℝ) (hσ : |σ| = 1) : σ*φ t ≤ R*ψ t := by
    have h₀ := (le_abs_self (σ*φ τ)).trans (by rw [abs_mul,hσ,one_mul]; exact hx :
      |σ*φ τ| ≤ R*ψ τ)
    have hi : Icc τ t ⊆ Icc τ T := Icc_subset_Icc_right ht.2
    refine sub_nonpos.mp (nonpos_of_deriv_on_positive (φ := fun s => σ*φ s-R*ψ s) (t := t)
      (((g.fst.const_mul σ).sub (g.snd.const_mul R)).mono hi)
      (sub_nonpos.mpr h₀) ?_ (right_mem_Icc.mpr ht.1))
    intro u hu ha
    have hu' := Ioo_subset_Ioo_right ht.2 hu
    obtain ⟨hf,hg⟩ := g.ode u hu'
    exact ⟨_,h.boundary (Ioo_subset_Icc_self hu') hσ (hy _ (Ioo_subset_Icc_self hu))
      (sub_pos.mp ha).le,(hf.const_mul σ).sub (hg.const_mul R)⟩
  exact abs_le.mpr ⟨by linarith [hsign (-1) (by simp)],by simpa using hsign 1 (by simp)⟩

theorem slow_bound (ht : t ∈ Icc τ T) (hv : 0 ≤ r) (hx : |a| ≤ R*r) :
    |W₀.c t*a+W₀.d t*r| ≤ H*r := by
  obtain ⟨_,_,hc,hd⟩ := h.bound t ht
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hv]
  exact (add_le_add (mul_le_mul hc hx (abs_nonneg _) h.positive.le)
    (mul_le_mul_of_nonneg_right hd hv)).trans
    ((show C*(R*r)+C*r = C*(R+1)*r by ring).le.trans (mul_le_mul_of_nonneg_right h.weak hv))

end ModeCone

end FoldManifolds
