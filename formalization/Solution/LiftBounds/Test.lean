module
public import Solution.LiftBounds.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Both tests of the lifted differential on one common input and level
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
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

def accurate (p : Data) (l : ℕ) (b C M N δ e E₀ D₀ a t : ℝ) :=
  rootRate p e (forceLip p l b C)*(2*a) ≤ 1 ∧
  sameCost p l b C M N e D₀*δ ≤ a^3 ∧
  E₀*(sameCost p l b C M N e D₀*δ*thermalFactor p (forceLip p l b C) e t +
      moveCost (forceLip p l b C)*a) ≤ e^10

theorem Beside.both (h : Beside (20*e^9) Q P) (h' : Beside (20*e^9) Q' P')
    (hh : Beside (20*e^9) P P') (he : e ∈ Ioc 0 (1/16))
    (hq : Split Q) (hq' : Split Q') (i : Test) :
    score Q Q' i ≤ 480*e^9 := by
  have hp := he.1
  have hs := pow_le_pow_left₀ hp.le he.2 9
  have hi := h.chain h' hh (by positivity) (by linarith)
  exact (hq.score_stable hq' (by positivity) (by linarith) hi i).trans_eq (by ring)

theorem both_tests (h : AtRoot p l pde K b C M δ N e H A κ' g')
    (hg : EntranceData p n κ) (h₀ : MatchedLabels p n e u u')
    (he : e ∈ Ioc 0 (1/16)) (hr : HighRank p (d*2) U) (hd : 1/(n:ℝ)^d ≤ p.r)
    (ha : a ∈ Ioc 0 (1/4)) (ht : t ∈ Ico 1 (last p e)) (hs : s ∈ Ico 1 (last p e))
    (hΔ : |s-t| ≤ a^2)
    (hB : HeatBasis p n e E₀ A κ s u P) (hB' : HeatBasis p pde e E₀ A κ' t u' P')
    (hq : Split Q) (hq' : Split Q') (hb : Beside (20*e^9) Q P) (hb' : Beside (20*e^9) Q' P')
    (hm : (2+3*lateMove p l b C δ e)*a ≤ e^10)
    (hx : accurate p l b C M N (1/(n:ℝ)^d+‖u-u'‖) e E₀ (U e) a t) (i : Test) :
    score Q Q' i ≤ 480*e^9 :=
  hb.both hb' (compare_bases h hg h₀ hr hd ha ht hs hΔ hx.1 hB hB' hx.2.1 hm hx.2.2)
    he hq hq' i

end FoldManifolds

