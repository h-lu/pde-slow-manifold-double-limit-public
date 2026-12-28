module
public import Solution.OrdersUp.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliptic gain and the finite slow seed at the working frequency
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}

theorem Elliptic.up (h : Elliptic p n x y) (hπ : p.L = Real.pi)
    (hu : Rise p d D₁ (composeX p p.R.f 0 (pt x y))) (h₀ : (x 0)^2 ≤ D₀) :
    Rise p (d+1) ((D₀+4*D₁)*weightSum p) x := by
  have hD := hu.nn
  have h₁ := (sq_nonneg _).trans h₀
  refine rise_gain_zero (by rw [hπ]; exact Real.pi_pos) (by positivity) fun j => ?_
  by_cases hj : j = 0
  · rw [hj,q_zero,one_pow,one_mul]
    linarith
  have hr := (hu.project n).row j
  rw [← h.coeff,mul_pow] at hr
  have hq := pow_le_pow_left₀ (q_pos p j).le (q_pi_upper hπ (Nat.pos_of_ne_zero hj)) 2
  rw [pow_add]
  nlinarith only [hr,h₁,mul_le_mul_of_nonneg_right hq
    (mul_nonneg (pow_nonneg (q_pos p j).le d) (sq_nonneg (x j)))]

def boxEnergy (b : ℝ) := b^2

theorem FieldBox.squares (hx : FieldBox K b e v) (hK : 1 ≤ K) :
    ‖v.fst‖^2 ≤ boxEnergy b ∧ ‖v.snd‖^2 ≤ boxEnergy b :=
  ⟨pow_le_pow_left₀ (norm_nonneg _) ((le_mul_of_one_le_left (norm_nonneg _) hK).trans hx.1) _,
   pow_le_pow_left₀ (norm_nonneg _) ((le_mul_of_one_le_left (norm_nonneg _) hK).trans hx.2.1) _⟩

theorem low_power (p : Data) (d : ℕ) (hw : ‖u‖ < 2*p.r) (hu : low p e u = u) :
    Rise p d (q p (J p e)^d * (2*p.r)^2) (ext u) := by
  have hs := rise_support p d ((ext_clip _ _).symm.trans (congrArg ext hu)) (J_pos p e)
  rw [norm_ext] at hs
  exact hs.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (pow_nonneg (q_pos p _).le _))

theorem low_base (p : Data) (d : ℕ) (hw : ‖u‖ < 2*p.r) (hu : low p e u = u) :
    Rise p d (2*(p.b^2+q p (J p e)^d * (2*p.r)^2)) (atBase p u) :=
  (rise_flat p d p.b).add (low_power _ d hw hu)

end FoldManifolds

