module
public import Solution.SlowSquare.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact mixed problem for slow responses about a common base
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

def slowSplit (p : Data) (e : ℝ) (j : ℕ) : Prop := j < J p e

theorem slow_edges (p : Data) (he : 0 ≤ e) :
    MixedEdges (fun j => slowRate p e j + -(e*M p e)) (slowSplit p e) := by
  unfold slowSplit slowRate M
  constructor
  · intro j hj
    simp only [← sub_eq_add_neg]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (μ_mono p (by omega)) he)
  intro j hj
  simp only [← sub_eq_add_neg]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (μ_mono p (by omega)) he)

def selfPotential (p : Data) (e : ℝ) (x : ℝ → X) := slowPotential p e x x

theorem SlowBox.flux_identity (h : SlowBox p e a) (n : ℕ) (x y z L : ℝ → X) (t : ℝ) :
    (slowAction p n a (slowPotential p e x y) (x-y) -
      slowAction p n a (slowPotential p e z y) (z-y) -
      slowAction p n a (selfPotential p e y) L) t =
      slowProduct p n a (slowPotential p e x z t) ((x-y-(z-y)-L) t) +
      slowProduct p n a ((x-y) t + (z-y) t) (L t) := by
  have hd (x y : ℝ → X) : slowAction p n a (slowPotential p e x y) (x-y) t =
      feedback p n e a x t - feedback p n e a y t := by
    simp only [slowAction,slowPotential,feedback,slowProduct_diff h.hh h.hL,restoreSlow,
      add_sub_add_left_eq_sub,Pi.sub_apply]
  have hg : (x-y) t + (z-y) t = slowPotential p e x z t - selfPotential p e y t := by
    simp only [slowPotential,selfPotential,restoreSlow,Pi.sub_apply]
    abel
  rw [Pi.sub_apply,Pi.sub_apply,hd,hd,sub_sub_sub_cancel_right,← hd,hg,
    sub_sub_sub_cancel_right,Pi.sub_apply (x-z) L,slowProduct_sub h.hh h.hL,
    slowProduct_sub_right h.hh h.hL,slowAction,slowAction]
  rw [← add_sub_assoc,sub_add_cancel]

namespace SlowBox
variable (h : SlowBox p e a)
include h

theorem test (hl : past p e ≤ l) (hu : u ≤ last p e)
    (hd : 0 < d) (hd' : 1/d ≤ stepLength p e) (hi : i ∈ Icc (-p.h) p.h)
    (hx : SlowBranch p n e a l u x) (hy : SlowBranch p n e a l u y)
    (hz : SlowBranch p n e a l u z) (hL : SlowLinear p n e a l u (selfPotential p e y) L)
    (hxy : ‖(x-y) l‖ ≤ 1) (htail : ∀ j, d ≤ slowRate p e j + -(e*M p e) ∨ (x-y) l j = 0)
    (hc : L l = (x-y) l) (h₀ : ∀ j < J p e, L u j = 0)
    (h₁ : ∀ j < J p e, x u j = z u j) (hN : ∀ t ∈ Icc l u, ‖(z-y) t‖ ≤ N) :
    FluxTest p n (slowRate p e) (slowSplit p e) l u a (e*M p e) d i
      (2*slowWidth p) (stepLength p e) N (x-y) L (z-y)
      (freeHeat (slowRate p e) l ((x-y) l))
      (slowAction p n a (slowPotential p e x y) (x-y))
      (slowAction p n a (selfPotential p e y) L)
      (slowAction p n a (slowPotential p e z y) (z-y)) (slowPotential p e x z) := by
  have he := slowRate_nonneg p h.he.1.le
  refine ⟨hi,h.hh,h.hL,h.ha,mul_nonneg h.he.1.le (μ_nonneg p _),hd,by linarith [h.width],
    hd',interval hl hu,h.small,he,slow_edges _ h.he.1.le,(hx.change hy h).ode,hL.ode,
    (hz.change hy h).ode,freeHeat_flow he hx.ode.order _,freeHeat_start _ _ _,hc,hxy,
    htail,h₀,?_,hN,fun _ ht => hx.coeff hz ht,fun _ ht => (hx.change hy h).strong h ht,
    fun _ ht => rolled_linear h.hh h.hL h.ha hi _ _ (hL.bound _ ht) rfl,
    fun t _ => h.flux_identity n x y z L t⟩
  intro j hj
  rw [sub_sub_sub_cancel_right,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,h₁ j hj,sub_self]

end SlowBox

end FoldManifolds
