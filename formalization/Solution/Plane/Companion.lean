module
public import Solution.Plane.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The low companion column and its slow coordinate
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

variable {U : ℝ} {P Q : Col} {α₀ : ℝ}

structure TurnBudget (p : Data) (l : ℕ) (b C M N D₀ H L B e : ℝ) (j : ℕ) (U : ℝ) : Prop where
  large : 4 ≤ U
  speed : C+1 ≤ U
  inverse : e⁻¹ ≤ U
  line : lineCap p C * Real.exp (4*p.b*waveDrag p C) ≤ U
  slow : Real.exp (4*p.b*(waveDrag p C+μ p 2))/e ≤ U
  mixed : 2*mixedCap p C D₀ H * Real.exp ((4*C+3)*(4*p.b/e)) ≤ U
  normal : Real.exp (normalCap p C*(4*p.b/e)) ≤ U*testFloor p L B j
  free : freeCost p l b C e ≤ U
  change : freeBend p l b C M N e ≤ U
  time : speedBend p l (j+1) b C M e ≤ U
  taylor : columnTaylor p l b C M N H e ≤ U
  initial : rootLip p+1 ≤ U

def partnerFast (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (m : ℕ) (t : ℝ) :=
  if m = 0 then p.R.f (rowPoint p A e t) else waveFast p n e τ A k m t
def partnerSlow (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical) (m : ℕ) (t : ℝ) :=
  if m = 0 then -e else waveSlow p n e τ A k m t
def partnerColumn (p : Data) (n : ℕ) (e τ : ℝ) (A : ℝ → ℝ) (k : Critical)
    (m : ℕ) (w : W) (t : ℝ) :=
  if m = 0 then freeVelocity p n e τ (A τ) k w t
  else freeColumn p n e τ (A τ) k w (modeLabel m) t

theorem TurnBudget.pos (h : TurnBudget p l b C M N D₀ H L B e j U) : 0 < U :=
  lt_of_lt_of_le (by norm_num) h.large

theorem TurnBudget.sq (h : TurnBudget p l b C M N D₀ H L B e j U) : U ≤ U^2 :=
  le_self_pow₀ (le_trans (by norm_num) h.large) (by decide)

namespace WaveLaunch
variable (g : WaveLaunch p n l K b C M e τ T δ A k)
include g

theorem upper_time (ht : t ∈ Icc τ T) : t-τ ≤ 4*p.b/e :=
  (le_div_iff₀ g.small.1).mpr ((mul_comm _ _).trans_le (g.age ht))

theorem slow_floor (hk : keeps n m) (hp : 0 < m) (hm : m ≤ 2) (ht : t ∈ Icc τ T) :
    1 ≤ Real.exp (4*p.b*(waveDrag p C+μ p 2))*waveSlow p n e τ A k m t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((g.harmonic hp hk).uniform ht (g.age ht)).1
    (Real.exp_pos _).le)
  rw [attenuation,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
  have ha := mul_le_mul_of_nonneg_left (g.age ht) (μ_nonneg p m)
  linarith only [ha,mul_le_mul_of_nonneg_left (μ_mono p hm) g.entry.le]

variable (h : TurnBudget p l b C M N D₀ H L B e j U)
include h

theorem partner_size (hk : keeps n m) (ht : t ∈ Icc τ T) :
    |partnerFast p n e τ A k m t|+|partnerSlow p n e τ A k m t| ≤ U := by
  unfold partnerFast partnerSlow
  split
  · rw [abs_neg,abs_of_pos g.small.1]; exact (add_le_add (g.speed ht) g.one).trans h.speed
  next hp =>
    have hh := g.harmonic (Nat.pos_of_ne_zero hp) hk
    have hy := (hh.uniform ht (g.age ht)).2
    have hx : attenuation e (μ p m) (t-τ) ≤ 1 :=
      fade_le_one (mul_nonneg g.small.1.le (μ_nonneg p m)) (sub_nonneg.mpr ht.1)
    refine le_trans ?_ h.line
    rw [lineCap,abs_of_pos (hh.pos ht)]
    have hr := (hh.ratio ht).trans (mul_le_mul_of_nonneg_right
      (g.tilt_le (Nat.pos_of_ne_zero hp)) (hh.pos ht).le)
    exact (add_le_add_left hr _).trans (by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_left (hy.trans (mul_le_of_le_one_right
        (Real.exp_pos _).le hx)) g.line_pos.le)

theorem partner_floor (hk : keeps n m) (hm : m ≤ 2) (ht : t ∈ Icc τ T) :
    1 ≤ U * |partnerSlow p n e τ A k m t| := by
  rw [partnerSlow]
  split
  · rw [abs_neg,abs_of_pos g.small.1,← div_le_iff₀ g.small.1,one_div]; exact h.inverse
  next hp =>
    have hd := g.harmonic (Nat.pos_of_ne_zero hp) hk
    rw [abs_of_pos (hd.pos ht)]
    exact (g.slow_floor hk (Nat.pos_of_ne_zero hp) hm ht).trans
      (mul_le_mul_of_nonneg_right (((div_le_iff₀ g.small.1).mp h.slow).trans
        (mul_le_of_le_one_right h.pos.le g.one)) (hd.pos ht).le)

end WaveLaunch

end FoldManifolds

