module
public import Solution.PulseMove.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay and forced portions of a variation around its observation time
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
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}

def rootRate (p : Data) (e L : ℝ) := slowRate p e (J p e-1)+barrierRate p L

theorem rootRate_nn (p : Data) (he : 0 ≤ e) (hL : 0 ≤ L) : 0 ≤ rootRate p e L :=
  add_nonneg (slowRate_nonneg _ he _) (hL.trans (barrierRate_le _ hL))

theorem Moderate.root_rate (hB : 1 ≤ p.B) (L : ℝ) (hL : 0 ≤ L) :
    Moderate p (fun e => rootRate p e L) := by
  apply Subexp.mono (Moderate.plus ((entry_frequency hB).mu p) (Moderate.const hB (barrierRate p L)) hB)
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with e he
  rw [abs_of_nonneg (rootRate_nn p he.1.le hL)]
  exact add_le_add_left (mul_le_of_le_one_left (μ_nonneg _ _) he.2) _

theorem room_above (hL : 0 < p.L) (hB : 1 ≤ p.B) (L : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 1+4*L ≤ slowRate p e (J p e) - rootRate p e L := by
  filter_upwards [self_mem_nhdsWithin,wide_barrier hL hB (1+4*L+barrierRate p L)]
    with e he h₁
  have hs := slowGap_separated (p := p) hL (show 0 < e from he)
    (Nat.sub_lt (J_pos p e) one_pos).ne
  have hv := slowRate_mono p (show 0 < e from he).le (Nat.sub_le (J p e) 1)
  rw [slowGap,abs_of_nonpos (sub_nonpos.mpr hv)] at hs
  unfold rootRate
  linarith only [hs,h₁ _ le_rfl]

structure ColumnMotion (p : Data) (e L : ℝ) (Y F : Path) : Prop where
  rate : 0 < e
  lip : 0 ≤ L
  dyn : Evolution p pde e (past p e) (last p e) Y F
  size : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ L*‖Y t‖
  control : ∀ t ∈ stepInterval p e, ∀ s ∈ stepInterval p e,
    pulse (barrierRate p L) t s * pastWeight p e t (J p e-1) s * ‖Y s‖ ≤ ‖Y t‖
  start : P (J p e) (Y (past p e)).snd = (Y (past p e)).snd

end FoldManifolds
