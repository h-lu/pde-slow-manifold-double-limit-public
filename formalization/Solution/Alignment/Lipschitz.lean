module
public import Solution.Alignment.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast displacement controlled by the increment of its mean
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

theorem TimeCurve.lip {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] {F G : ℝ → U} (h : TimeCurve τ u F G) (hs : s ∈ Icc τ u)
    (ht : t ∈ Icc τ u) (hc : ∀ t ∈ Icc τ u, ‖G t‖ ≤ c) :
    ‖F t-F s‖ ≤ c*|t-s| := by
  wlog hh : s ≤ t generalizing s t
  · rw [norm_sub_rev,abs_sub_comm]
    exact this ht hs (le_of_not_ge hh)
  have hi := (h.restrict hs.1 ht.2).norm (continuousOn_const (c := c))
    (fun _ hx => hc _ (Icc_subset_Icc hs.1 ht.2 hx)) (right_mem_Icc.mpr hh)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm,abs_of_nonneg (sub_nonneg.mpr hh)]
    using hi

theorem AgedDriver.wave_abs (m₀ : AgedDriver p n l K b C e η u r a Y)
    (h : ForceJets p l K b C M) (hs : s ∈ Icc (2*a/η) u) (ht : t ∈ Icc (2*a/η) u) :
    ‖wavePath Y t-wavePath Y s‖ ≤ |η*(t-s)| *speedBound p l b C a r := by
  wlog hh : s ≤ t generalizing s t
  · rw [norm_sub_rev,abs_mul,abs_sub_comm,← abs_mul]
    exact this ht hs (le_of_not_ge hh)
  rw [abs_of_nonneg (mul_nonneg m₀.rate.le (sub_nonneg.mpr hh))]
  exact m₀.lip h hs ⟨hh,ht.2⟩

theorem observed_mean (hs : s ≤ p.h) (w w' : E) :
    |aMean w-aMean w'| ≤ ‖obs p s (w-w')‖ := by
  refine le_trans ?_ (observed_components _ _ _ _).1
  simpa [aMean,lower_coord p hs] using coord_le (lower p s (w.fst-w'.fst)) 0

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u)
include h

theorem by_mean (hι : ι ≤ 1) (hs : s ∈ Icc (3*a/e) u) (hv : v ∈ Icc (3*a/e) u) :
    ‖(Y v).fst-(Y s).fst‖ ≤ 2*|aMean (Y v)-aMean (Y s)| := by
  wlog hh : s ≤ v generalizing s v
  · rw [norm_sub_rev,abs_sub_comm]
    exact this hv hs (le_of_not_ge hh)
  have hm := (h.rise.restrict hs.1 hv.2 hh).toTimeCurve.times 2
  have hi := (h.velocity.restrict hs.1 hv.2).norm hm.speed (fun t ht => ?_) (right_mem_Icc.mpr hh)
  · rw [hm.ftc (right_mem_Icc.mpr hh)] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr (show aMean (Y s) ≤ aMean (Y v) from h.rise.change.mono.monotoneOn hs hv hh)),mul_sub]
    exact hi
  have ht' := Icc_subset_Icc hs.1 hv.2 ht
  have hr := h.speed_pos ht'
  have hc := (h.cone _ ht').2
  have hl := split_norm (fastVelocity p n e Y t)
  unfold meanSpeed at hr ⊢
  rw [abs_of_pos hr] at hl
  linarith only [hc,hl,mul_le_of_le_one_left hr.le hι]

theorem fast_band (hs : s ∈ Icc (3*a/e) (8*a/e)) (hv : v ∈ Icc (3*a/e) (8*a/e)) :
    ‖(Y v).fst-(Y s).fst‖ ≤ 2*baseSlope p*|e*(v-s)| := by
  rw [abs_mul,abs_of_pos h.rate,← mul_assoc]
  exact (h.velocity.restrict le_rfl (h.left.le.trans h.exit.2.le)).lip hs hv h.cap

theorem slow_band (hh : speedBound p q.l q.b q.C a r ≤ 1)
    (hs : s ∈ Icc (3*a/e) u) (hv : v ∈ Icc (3*a/e) u) :
    ‖(Y v).snd-(Y s).snd‖ ≤ 2*|e*(v-s)| := by
  have hi := h.wave_abs q.domain (Icc_subset_Icc_left h.slow_age hs) (Icc_subset_Icc_left h.slow_age hv)
  have hw := hi.trans (mul_le_of_le_one_right (abs_nonneg _) hh)
  have hc : bMean (Y v)-bMean (Y s) = -(e*(v-s)) := by
    rw [h.clock_eq v ⟨h.positive_start.le.trans hv.1,hv.2⟩,
      h.clock_eq s ⟨h.positive_start.le.trans hs.1,hs.2⟩,clock,clock]
    ring
  refine (split_norm _).trans ?_
  rw [lp.coeFn_sub,Pi.sub_apply,Q_sub]
  change |bMean (Y v)-bMean (Y s)|+‖wavePath Y v-wavePath Y s‖ ≤ _
  rw [hc,abs_neg,two_mul]
  exact add_le_add le_rfl hw

end Flight

end FoldManifolds
