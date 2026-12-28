module
public import Solution.Capture.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clock error along every launched orbit through its first exit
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
variable {f₀ f₁ : ℝ → X}

def labelPath (Y : Path) (t : ℝ) := tail (Y t).snd

theorem labelPath_norm (Y : Path) (t : ℝ) : ‖labelPath Y t‖ = ‖wavePath Y t‖ := by
  rw [labelPath,← norm_ext,ext_tail]; rfl

theorem labelPath_diff (Y Z : Path) (s t : ℝ) :
    ‖labelPath Y s-labelPath Z t‖ = ‖wavePath Y s-wavePath Z t‖ := by
  rw [labelPath,labelPath,← norm_ext,← extLI_apply,extLI.map_sub,extLI_apply,extLI_apply,
    ext_tail,ext_tail]; rfl

theorem labelPath_slow (Y Z : Path) (s t : ℝ) :
    ‖labelPath Y s-labelPath Z t‖ ≤ ‖(Y s).snd-(Z t).snd‖ := by
  rw [labelPath_diff,wavePath,wavePath,← Q_sub]
  exact norm_Q_le _

structure SweepRoom (q : PreparedModel p) (D₀ a r R c : ℝ) : Prop extends
    CaptureRoom q a r where
  signed : SignedRange q.branch R c
  inside : r < R
  initial : D₀ + q.branch.C/q.branch.c*r < -ub p

theorem PreparedModel.sweep_room (q : PreparedModel p) (hR : SignedRange q.branch R c)
    (hD : D₀ < -ub p) (ha : 0 < a) : ∀ᶠ r in 𝓝[>] (0:ℝ), SweepRoom q D₀ a r R c := by
  filter_upwards [q.capture_room ha,Ioo_mem_nhdsGT hR.radius.1,
    tiny_mul (q.branch.C/q.branch.c) (sub_pos.mpr hD)] with r hr hs hi using
      ⟨hr,hR,hs.2,by linarith⟩

structure SweepTime (q : PreparedModel p) (a c e : ℝ) : Prop where
  decay : q.Decayed a e
  window : Real.pi/sweepRate q.branch c*foldScale e^2 ≤ a

theorem PreparedModel.sweep_time (q : PreparedModel p) (ha : 0 < a) (c : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), SweepTime q a c e := by
  filter_upwards [q.decayed ha,((foldScale_limit.pow 2).const_mul
    (Real.pi/sweepRate q.branch c)).eventually
      (eventually_le_nhds (by simpa using ha))] with e he hh using ⟨he,hh⟩

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u) (m₀ : SweepRoom q D₀ a r R c)
include h

theorem label (hs : s ∈ Icc 0 u) : ‖labelPath Y s‖ ≤ r := by
  rw [labelPath_norm]
  exact (wave_slow _).trans (h.amplitude _ hs)

include m₀

theorem sweep (he : q.Decayed a e) :
    Sweep q.branch n R c q.meanGain e (4*a/e) u (aMean ∘ Y) (meanSpeed p n e Y)
      (labelPath Y) := by
  have hi := Icc_subset_Icc_left (b := u) h.four
  refine ⟨m₀.signed,⟨h.rate,h.parameter⟩,q.meanGain_pos,
    h.rise.toTimeCurve.restrict h.four le_rfl,h.rise.change.mono.monotoneOn.mono hi,
    ?_,fun _ hs => h.mean_range (h.late_mem hs),?_,
    fun _ hs => (h.label (h.late_mem hs)).trans_lt m₀.inside,?_,
    fun _ hs => (h.speed_pos (hi hs)).le,fun _ hs => h.mean_small m₀.toCaptureRoom he hs⟩
  · have hv : 4*a/e ∈ Icc 0 (8*a/e) :=
      ⟨h.positive_start.le.trans h.four,div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le⟩
    have hh := (aMean_difference _ _).trans (h.first_band _ hv)
    change |aMean (Y (4*a/e))-aMean (rootState p)| ≤ D₀ at hh
    rw [aMean_root] at hh
    have hz := h.label (Icc_subset_Icc_right (h.left.le.trans h.exit.2.le) hv)
    have ha := q.branch.af_lipschitz n
      ((hz.trans_lt m₀.inside).trans_le (m₀.signed.radius.2.trans q.branch.room.2))
      (by simpa using q.branch.rpos : ‖(0:W)‖ < q.branch.rad)
    rw [q.branch.af_zero,sub_zero,sub_zero] at ha
    have ha' := ha.trans (mul_le_mul_of_nonneg_left hz (div_pos q.branch.pos q.branch.cpos).le)
    rw [Function.comp_apply]
    linarith only [(abs_le.mp hh).2,(abs_le.mp ha').1,m₀.initial]
  · intro s hs
    rw [← h.clock _ (h.late_mem hs)]
    exact h.slow_range (h.late_mem hs)
  · intro s hs v hv
    rw [labelPath_diff]
    have hh := h.wave_abs q.domain (Icc_subset_Icc_left h.slow_age (hi hs))
      (Icc_subset_Icc_left h.slow_age (hi hv))
    rw [abs_mul,abs_of_pos h.rate] at hh
    exact hh.trans (mul_le_of_le_one_right (mul_nonneg h.rate.le (abs_nonneg _)) m₀.slow)

theorem clock_error (he : SweepTime q a c e) (hs : s ∈ Icc (5*a/e) u) :
    |q.branch.clipped n (aMean (Y s)) (labelPath Y s) - clock p e s| ≤
      sweepGain q.branch c q.meanGain * foldScale e^2 := by
  have hi : 4*a/e ≤ s := (div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le).trans hs.1
  refine (h.sweep m₀ he.decay).delay_estimate ⟨hi,hs.2⟩ ?_
  have hh : Real.pi/sweepRate q.branch c/foldScale e ≤ a/e := by
    rw [le_div_iff₀ h.rate]
    refine le_trans ?_ he.window
    conv => lhs; rhs; rw [← foldScale_cube h.rate.le]
    have := foldScale_pos h.rate
    field_simp
    exact le_rfl
  have hc : 4*a/e+a/e = 5*a/e := by ring
  linarith only [hh,hc,hs.1]

end Flight

end FoldManifolds

