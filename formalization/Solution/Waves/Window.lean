module
public import Solution.Waves.Energy
public import Solution.Cone.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single family of mode cones through an enlarged exit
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

def waveWidth (p : Data) (C : ℝ) := 4*C+|qb p|
def waveTilt (p : Data) (C : ℝ) (j : ℕ) := waveWidth p C/μ p j
def waveDrag (p : Data) (C : ℝ) := C*(waveTilt p C 1+1)

structure WaveWindow (p : Data) (l : ℕ) (K b C M e τ T : ℝ) (A : ℝ → ℝ) : Prop
    extends LaunchTime p e τ, ForceJets p l K b C M where
  endTime : T ∈ launchSpan p e τ
  scalar : ScalarOrbit p e τ T A
  band : ∀ t ∈ Icc τ T, |A t| < p.d
  slope : ∀ t ∈ Icc τ T, (waveMatrix p A e).a t ≤ μ p 1/4
  unit : e ≤ 1/4
  stiff : e*(μ p 1+waveDrag p C) ≤ μ p 1/4

namespace WaveWindow
variable (h : WaveWindow p l K b C M e τ T A)
include h

theorem span : Icc τ T ⊆ launchSpan p e τ := Icc_subset_Icc_right h.endTime.2

theorem in_box (ht : t ∈ Icc τ T) : rowPoint p A e t ∈ closedBall 0 b :=
  h.scalar_box (by rw [abs_of_pos h.small.1]; exact h.small.2)
    (h.band t ht).le (clock_le p h.order h.small (h.range (h.span ht)))

theorem cap : WaveCap (waveMatrix p A e) τ T C := by
  refine ⟨h.budget.2.1,fun t ht => ?_⟩
  have ht' := h.in_box ht
  exact ⟨(h.extra.scalar.1.partial norm_eU).value ht',(h.extra.scalar.1.partial norm_eV).value ht',
    (h.extra.scalar.2.partial norm_eU).value ht',(h.extra.scalar.2.partial norm_eV).value ht'⟩

theorem width : 0 < waveWidth p C := add_pos_of_pos_of_nonneg
  (mul_pos (by norm_num) h.budget.2.1) (abs_nonneg _)

theorem tilt (hj : 0 < j) : 0 < waveTilt p C j := div_pos h.width (μ_pos p h.length hj)

theorem tilt_le (hj : 0 < j) : waveTilt p C j ≤ waveTilt p C 1 :=
  div_le_div_of_nonneg_left h.width.le (μ_pos p h.length Nat.one_pos) (μ_mono _ hj)

theorem drag : 0 < waveDrag p C := mul_pos h.budget.2.1 (add_pos (h.tilt Nat.one_pos) one_pos)

theorem cone (hj : 0 < j) : ModeCone (waveMatrix p A e) e (μ p j) τ T C
    (waveTilt p C j) (waveDrag p C) := by
  have hm : μ p 1 ≤ μ p j := μ_mono p hj
  have hL := μ_pos p h.length hj
  refine ⟨h.cap,h.small.1,hL,h.tilt hj,?_,mul_le_mul_of_nonneg_left
    (add_le_add_left (h.tilt_le hj) _) h.budget.2.1.le,?_,fun t ht =>
    (h.slope t ht).trans (by linarith)⟩
  · rw [waveTilt,div_mul_cancel₀ _ hL.ne',waveWidth]
    exact le_add_of_nonneg_right (abs_nonneg _)
  linarith only [h.stiff,mul_le_mul_of_nonneg_right h.unit (sub_nonneg.mpr hm)]

theorem line (hs : Sections p) (hj : 0 < j)
    (g : WaveEq (waveMatrix p A e) e (μ p j) τ T φ ψ)
    (hx : φ τ = rootSlope p j) (hy : ψ τ = 1) :
    WaveLine (waveMatrix p A e) e (μ p j) τ T C (waveTilt p C j) (waveDrag p C) φ ψ := by
  refine ⟨g,h.cone hj,?_,hy⟩
  have hl := μ_pos p h.length hj
  have hd : μ p j ≤ μ p j-pb p := by linarith [hs.2.2.2.2.1]
  rw [hx,rootSlope,abs_div,abs_of_pos (hl.trans_le hd),waveTilt]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hl hd).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left ?_) hl.le)
  linarith [h.budget.2.1]

theorem age (ht : t ∈ Icc τ T) : e*(t-τ) ≤ 4*p.b := by
  have hh : t*e ≤ 3*p.b := (le_div_iff₀ h.small.1).mp (h.span ht).2
  have hu := (past_bounds p h.order e).1.trans h.start.1
  linarith only [hh,h.small.2,mul_le_mul_of_nonneg_left hu h.small.1.le]

theorem speed (ht : t ∈ Icc τ T) : |p.R.f (rowPoint p A e t)| ≤ C :=
  h.extra.scalar.1.value (h.in_box ht)

theorem motion (ht : t ∈ Icc τ T) (hs : s ∈ Icc τ T) :
    |A t-A s| ≤ C*|t-s| := by
  have hi := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hu => (h.scalar _ hu).hasDerivWithinAt)
    (fun _ hu => (Real.norm_eq_abs _).trans_le (h.speed hu)) hs ht
  rwa [Real.norm_eq_abs,Real.norm_eq_abs] at hi

end WaveWindow

end FoldManifolds
