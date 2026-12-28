module
public import Solution.Alignment.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Control of a stopped curve by the distance of its mean from the exit level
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

structure EndControl (p : Data) (a e K t : ℝ) (Y : Path) : Prop where
  late : 3*a/e ≤ t
  hit : aMean (Y t) = p.ρ
  approach : ∀ v ∈ Icc (3*a/e) t, ∀ w ∈ Icc v t, ‖Y w-Y v‖ ≤ K*|aMean (Y v)-p.ρ|

theorem EndControl.compare (h : EndControl p a e K t Y) (h' : EndControl p a e K t' Z)
    (hs : s ≤ p.h) (hK : 0 ≤ K)
    (hd : ∀ v ∈ Icc 0 (min t t'), ‖obs p s (Y v-Z v)‖ ≤ R)
    (hv : v ∈ Icc 0 t) (ht : 0 ≤ t') :
    ∃ v' ∈ Icc 0 t', ‖obs p s (Y v-Z v')‖ ≤ (K+1)*R := by
  have hR := (norm_nonneg _).trans (hd _ (left_mem_Icc.mpr (le_min (hv.1.trans hv.2) ht)))
  rw [add_mul,one_mul]
  rcases le_or_gt v t' with hh|hh
  · exact ⟨v,⟨hv.1,hh⟩,(hd _ ⟨hv.1,le_min hv.2 hh⟩).trans (le_add_of_nonneg_left
      (mul_nonneg hK hR))⟩
  have ht' := hh.le.trans hv.2
  have hc := hd t' ⟨ht,le_min ht' le_rfl⟩
  have ha := (observed_mean hs _ _).trans hc
  rw [h'.hit] at ha
  refine ⟨t',right_mem_Icc.mpr ht,?_⟩
  rw [obs_sub _ hs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (obs p s (Y t')) _).trans (add_le_add ?_ ?_)
  · rw [← obs_sub _ hs]
    exact (norm_obs_le _ hs _).trans (h.approach _ ⟨h'.late,ht'⟩ _ ⟨hh.le,hv.2⟩ |>.trans
      (mul_le_mul_of_nonneg_left ha hK))
  · rwa [← obs_sub _ hs]

def endFactor (z : Corridor q) := 2*(3+3/z.c)

theorem endFactor_pos (z : Corridor q) : 0 < endFactor z := by
  have := z.positive
  unfold endFactor; positivity

theorem Flight.end_control (h : Flight z a r D₀ ι e n Y t u)
    (hι : ι ≤ 1) (h₁ : speedBound p q.l q.b q.C a r ≤ 1)
    (ht : t' ∈ Icc (3*a/e) u) (he : aMean (Z t') = p.ρ)
    (hr : ∀ v ∈ Icc (3*a/e) t', ∀ w ∈ Icc v t',
      ‖(Z w-Y w)-(Z v-Y v)‖ ≤ z.c/2*e*(w-v)) :
    EndControl p a e (endFactor z) t' Z := by
  refine ⟨ht.1,he,fun v hv w hw => ?_⟩
  have hv' := Icc_subset_Icc_right ht.2 hv
  have hw' := Icc_subset_Icc_left hv.1 (Icc_subset_Icc_right ht.2 hw)
  have hp := h.rate
  have hc := z.positive
  have h₂ := h.rise.gain hv' (Icc_subset_Icc_right ht.2 hw)
  have h₃ := h.rise.gain hw' (t := t') ⟨hw.2,ht.2⟩
  simp only [Function.comp_apply] at h₂ h₃
  have h₄ := (aMean_difference _ _).trans (hr v hv t' (right_mem_Icc.mpr hv.2))
  have hsub (x y : E) : aMean (x-y) = aMean x-aMean y := rfl
  rw [hsub,hsub,he] at h₄
  have hm : z.c/2*e*(t'-v) ≤ |aMean (Z v)-p.ρ| := by
    linarith only [(abs_le.mp h₄).1, h₂,h₃,neg_le_abs (aMean (Z v)-p.ρ)]
  have hy : aMean (Y w)-aMean (Y v) ≤ 2*|aMean (Z v)-p.ρ| := by
    linarith only [(abs_le.mp h₄).1,hm,neg_le_abs (aMean (Z v)-p.ρ),h₃,
      mul_nonneg (mul_pos hc hp).le (sub_nonneg.mpr hw.2)]
  have hy' := (h.rise.change.mono.monotoneOn hv' hw' hw.1)
  have hl := h.by_mean hι hv' hw'
  rw [abs_of_nonneg (sub_nonneg.mpr (show aMean (Y v) ≤ aMean (Y w) from hy'))] at hl
  have hs := h.slow_band h₁ hv' hw'
  rw [abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hw.1))] at hs
  have hh := pair_norm_le (Y w-Y v)
  rw [fast_sub,slow_sub] at hh
  have hx : e*(w-v) ≤ 2*|aMean (Z v)-p.ρ|/z.c := by
    rw [le_div_iff₀ hc]
    linarith only [hm,mul_nonneg (mul_pos hc hp).le (sub_nonneg.mpr hw.2)]
  rw [show Z w-Z v = ((Z w-Y w)-(Z v-Y v))+(Y w-Y v) by abel]
  refine (norm_add_le _ _).trans ?_
  rw [endFactor]
  have ha := hr v hv w hw
  have hh' : z.c/2*e*(w-v) ≤ |aMean (Z v)-p.ρ| :=
    (mul_le_mul_of_nonneg_left (sub_le_sub hw.2 le_rfl) (by positivity)).trans hm
  rw [div_eq_mul_inv] at hx ⊢
  linarith only [ha,hh',hh,hl,hs,hx,hy,abs_nonneg (aMean (Z v)-p.ρ),
    mul_nonneg (abs_nonneg (aMean (Z v)-p.ρ)) (inv_nonneg.mpr hc.le)]

end FoldManifolds
