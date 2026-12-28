module
public import Solution.QuadTube.Path
public import Solution.Jet.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact slow derivative and block form of the interior Jacobian
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}

theorem SlowBox.compose_slow (h : SlowBox p e a) (y : E) :
    composeX p p.R.g e y = (a/e) • reactionSquare p y.snd := by
  have hw : mode p p.R.g e y = fun j => ((a/e) • reactionSquare p y.snd) j := by
    funext j
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff h.he.1.ne',mul_comm]
    exact h.mode_value y j
  rw [composeX,hw,pack_field]

theorem SlowBox.differential (h : SlowBox p e a) (x y : E) :
    e • fderiv ℝ (composeX p p.R.g e) x y = a • mulX p (fastSlope x.snd) y.snd := by
  have hd := (square_deriv h.hh h.hL slowCL x).const_smul (a/e)
  rw [funext h.compose_slow]
  have he : fderiv ℝ (fun x : E => (a/e) • reactionSquare p x.snd) x y =
      (a/e) • mulX p (fastSlope x.snd) y.snd := DFunLike.congr_fun hd.fderiv y
  rw [he,smul_smul,mul_div_cancel₀ _ h.he.1.ne']

def quadJac (p : Data) (n : ℕ) (e a : ℝ) (Y V : Path) (t : ℝ) :=
  pt (fastProduct p n (fastFactor Y t) (V t).fst +
      fastProduct p n (crossFactor p e Y t) (V t).snd)
    (slowProduct p n a (fastSlope (restoreSlow p e (sPart Y) t)) (V t).snd)

theorem QuadCase.jac (h : QuadCase p) (hb : SlowBox p e a)
    (hg : ForceJets p d₀ K b C M) (ht : t ∈ stepInterval p e)
    (hx : ‖(Y t).fst‖ < p.d) (hz : ‖(Y t).snd‖ < p.d) (n : ℕ) (V : Path) :
    rhsJac p n e t (Y t) (0,V t) = quadJac p n e a Y V t := by
  obtain ⟨_,_,hd⟩ := hg.cubic
  rw [hd.interior_rhs hb.he ht hx hz,loadPair_apply,h.differential,P_add,Q_retained,
    ← P_smul,← Q_smul,hb.differential,Q_smul,P_smul,cutPoint,
    cut_inside p hb.cut hb.hd hx.le,cut_inside p hb.cut hb.hd hz.le]
  rfl

end FoldManifolds
