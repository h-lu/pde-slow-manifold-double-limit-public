module
public import Solution.Frozen.Velocity
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar implicit function on an open parameter domain
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set V} {T : Set (V × ℝ)} {x : V} {R C B m : ℝ} {k : ℕ}
  {F : V × ℝ → ℝ} {u : V → ℝ}

def verticalD (F : V × ℝ → ℝ) (x : V × ℝ) := fderiv ℝ F x (0,1)

structure ImplicitZero (S : Set V) (B m : ℝ) (F : V × ℝ → ℝ) (u : V → ℝ) : Prop where
  pos : 0 < m
  size : ∀ x ∈ S, |u x| < B
  root : ∀ x ∈ S, F (x,u x) = 0
  unique : ∀ x ∈ S, ∀ t, |t| < B → F (x,t) = 0 → u x = t
  slope : ∀ x ∈ S, verticalD F (x,u x) ≤ -m

namespace ImplicitZero
variable (h : ImplicitZero S B m F u)
include h

theorem neg (hx : x ∈ S) : verticalD F (x,u x) < 0 :=
  (h.slope _ hx).trans_lt (neg_lt_zero.mpr h.pos)

variable [CompleteSpace V]

theorem smooth (ho : IsOpen S) (hx : x ∈ S)
    (hf : ContDiffAt ℝ (k+1 : ℕ∞ω) F (x,u x)) :
    ContDiffAt ℝ (k+1 : ℕ∞ω) u x := by
  have hn : (k+1:ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ F (x,u x) ∘L ContinuousLinearMap.inr ℝ V ℝ).IsInvertible :=
    real_map_invertible _ (h.neg hx).ne
  let g := hf.implicitFunction hn hi
  have hg : ContDiffAt ℝ (k+1:ℕ∞ω) g x := hf.contDiffAt_implicitFunction hn hi
  have he : g x = u x := hf.implicitFunction_apply_self hn hi
  have hz : ∀ᶠ z in 𝓝 x, F (z,g z) = F (x,u x) := hf.eventually_apply_implicitFunction hn hi
  have hb : ∀ᶠ z in 𝓝 x, |g z| < B :=
    hg.continuousAt.abs.eventually (gt_mem_nhds (by simpa only [he] using h.size _ hx))
  apply hg.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx,hz,hb] with z hs hz hb
  exact h.unique _ hs _ hb (hz.trans (h.root _ hx))

theorem tangent (ho : IsOpen S) (hx : x ∈ S)
    (hf : ContDiffAt ℝ (k+1 : ℕ∞ω) F (x,u x)) (d : V) :
    fderiv ℝ F (x,u x) (d,fderiv ℝ u x d) = 0 := by
  have hn : (k+1:ℕ∞ω) ≠ 0 := by simp
  have hd := ((h.smooth ho hx hf).differentiableAt hn).hasFDerivAt
  have hi := (hf.differentiableAt hn).hasFDerivAt.comp x
    (f := fun z => (z,u z)) ((hasFDerivAt_id _).prodMk hd)
  have hz := hi.unique ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
    (by filter_upwards [ho.mem_nhds hx] with z hz using h.root _ hz))
  exact congrArg (fun T : V →L[ℝ] ℝ => T d) hz

theorem formula (ho : IsOpen S) (hx : x ∈ S)
    (hf : ContDiffAt ℝ (k+1 : ℕ∞ω) F (x,u x)) :
    fderiv ℝ u x = (-(verticalD F (x,u x))⁻¹) •
      (fderiv ℝ F (x,u x)).comp (ContinuousLinearMap.inl ℝ V ℝ) := by
  ext d
  have hh := h.tangent ho hx hf d
  rw [show (d,fderiv ℝ u x d) = (d,(0:ℝ)) + fderiv ℝ u x d • ((0:V),(1:ℝ)) by
    simp [Prod.smul_mk],map_add,map_smul,smul_eq_mul] at hh
  rw [smul_apply,smul_eq_mul,neg_mul,eq_neg_iff_add_eq_zero]
  apply mul_left_cancel₀ (h.neg hx).ne
  rw [mul_add,mul_inv_cancel_left₀ (h.neg hx).ne,add_comm,mul_comm (verticalD _ _),mul_zero]
  exact hh

end ImplicitZero

end FoldManifolds
