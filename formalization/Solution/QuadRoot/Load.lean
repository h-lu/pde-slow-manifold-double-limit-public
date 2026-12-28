module
public import Solution.QuadRoot.Margins
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact derivative of the quadratic fast reaction, in stored coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f g G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}

def reactionSquare (p : Data) (v : X) := mulX p v v
def fastSlope (v : X) := (2:ℝ) • v
def slowSlope (v : X) := flat (-1) - (4:ℝ) • v

theorem square_deriv (hh : 1/2 < p.h) (hL : 0 < p.L) (A : E →L[ℝ] X) (w : E) :
    HasFDerivAt (fun z => reactionSquare p (A z))
      (productCL hh hL (fastSlope (A w)) ∘L A) w := by
  have hd := ((productCL hh hL).hasFDerivAt.comp w A.hasFDerivAt).clm_apply A.hasFDerivAt
  have he : productCL hh hL (fastSlope (A w)) ∘L A =
      (productCL hh hL (A w) ∘L A) + ((productCL hh hL) ∘L A).flip (A w) := by
    apply ContinuousLinearMap.ext
    intro z
    change mulX p (fastSlope (A w)) (A z) = mulX p (A w) (A z) + mulX p (A z) (A w)
    rw [fastSlope,mulX_smul_left hh hL,mulX_comm p (A z),two_smul ℝ]
  rw [he]
  exact hd

namespace QuadCase
variable (h : QuadCase p)
include h

theorem compose_fast (e : ℝ) (x : E) :
    composeX p p.R.f e x = reactionSquare p x.fst - x.snd - (2:ℝ) • reactionSquare p x.snd := by
  have hw : mode p p.R.f e x = fun j =>
      (reactionSquare p x.fst - x.snd - (2:ℝ) • reactionSquare p x.snd) j := by
    funext j
    rw [h.model,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul]
    exact quadratic_mode p h.hh h.length 2 x.fst x.snd e j
  rw [composeX,hw,pack_field]

theorem differential (e : ℝ) (x y : E) :
    fderiv ℝ (composeX p p.R.f e) x y =
      mulX p (fastSlope x.fst) y.fst + mulX p (slowSlope x.snd) y.snd := by
  have hd := ((square_deriv h.hh h.length fastCL x).sub slowCL.hasFDerivAt).sub
    ((square_deriv h.hh h.length slowCL x).const_smul (2:ℝ))
  rw [funext (h.compose_fast e)]
  refine (DFunLike.congr_fun hd.fderiv y).trans ?_
  change mulX p (fastSlope x.fst) y.fst - y.snd - (2:ℝ) • mulX p (fastSlope x.snd) y.snd = _
  rw [slowSlope,mulX_sub_left h.hh h.length,mulX_flat h.hh h.length,neg_one_smul,
    mulX_smul_left h.hh h.length,show fastSlope x.snd = (2:ℝ) • x.snd from rfl,mulX_smul_left h.hh h.length,smul_smul,
    show (2:ℝ)*2 = 4 by norm_num]
  abel

end QuadCase

end FoldManifolds
