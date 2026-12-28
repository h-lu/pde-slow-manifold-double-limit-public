module
public import Solution.Window.RowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous diagonal derivative along an arbitrary previous path
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n k l : ℕ} {K : NNReal} {C b e : ℝ} {x : E} {t : ℝ}

theorem retained_fast_add (hr : retained n x) (hk : k < n) (a : ℝ) :
    retained n (x + pt (a • axis k) 0) := by
  have he : P n (a • axis k) = a • axis k := by
    apply eq_of_coords
    intro j
    by_cases hj : j = k
    · rw [hj,P_apply,ite_eq_left (show keeps n k from .inr hk)]
    · simp [P_apply,hj]
  simp [retained,P_add,he,hr.1,hr.2]

def fastVariation (k : ℕ) : ℝ × E := (0,pt (axis k) 0)

theorem variation_eq (t : ℝ) (x : E) (k : ℕ) (a : ℝ) :
    (t,x) + a • fastVariation k = (t,x + pt (a • axis k) 0) := by
  apply Prod.ext
  · change t + a*(0:ℝ) = t
    simp
  · change x + pt (a • axis k) (a • (0:X)) = _
    rw [smul_zero]

def diagRow (p : Data) (n k : ℕ) (e : ℝ) (t : ℝ) (x : E) :=
  fderiv ℝ (cutMode p n p.R.f e k) (t,x) (fastVariation k)

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ)
  (hR : Budget l b C p.R) (hk : k < n)

include hh hL hχ hR hk in
theorem diagonal_smooth (hr : retained n x)
    (hb : ∀ s, values p e (cutPoint p e t x) s ∈ closedBall 0 b) :
    ContDiffAt ℝ 1 (cutMode p n p.R.f e k) (t,x) := by
  refine cutMode_smooth hL hχ ((Nat.zero_le k).trans_lt hk) (x := (t,x)) ?_ k
  intro s _
  rw [rowValues_eq hh hL hχ (t,x) hr]
  exact (hR.2.2.1 _ (hb s)).1

include hh hL hχ hR hk in
theorem diagonal_derivative (hr : retained n x)
    (hb : ∀ s, values p e (cutPoint p e t x) s ∈ closedBall 0 b) :
    HasDerivAt (fun a : ℝ => force p n e (cutPoint p e t (x+pt (a • axis k) 0)) k)
      (diagRow p n k e t x) 0 := by
  let g := fun a : ℝ => (t,x) + a • fastVariation k
  have hg : HasDerivAt g (fastVariation k) 0 := by
    simpa only [one_smul,g] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (fastVariation k)).const_add (t,x))
  have hd := ((diagonal_smooth hh hL hχ hR hk hr hb).differentiableAt one_ne_zero).hasFDerivAt
  have he : HasFDerivAt (cutMode p n p.R.f e k)
      (fderiv ℝ (cutMode p n p.R.f e k) (t,x)) (g 0) := by simpa [g] using hd
  refine (he.comp_hasDerivAt 0 hg).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  dsimp only [g,Function.comp_apply,force]
  rw [ite_eq_left (show keeps n k from .inr hk),variation_eq,
    cutMode_eq hh hL hχ (t,x+pt (a • axis k) 0) (retained_fast_add hr hk a)]

include hh hL hχ hR hk in
theorem diagonal_along {I : Set ℝ} {Z : Path} (hc : ContinuousOn Z I)
    (hr : ∀ t ∈ I, fluc n (Z t))
    (hb : ∀ t ∈ I, ∀ s, values p e (cutPoint p e t (Z t)) s ∈ closedBall 0 b) :
    ContinuousOn (fun t => diagRow p n k e t (Z t)) I := by
  have hz : ContinuousOn (fun t => (t,Z t)) I := continuousOn_id.prodMk hc
  intro t ht
  have hd := (diagonal_smooth hh hL hχ hR hk (hr t ht).1 (hb t ht)).continuousAt_fderiv
    one_ne_zero
  exact (hd.comp_continuousWithinAt (f := fun r => (r,Z r)) (hz t ht)).clm_apply
    continuousWithinAt_const

include hh hL hχ hR hk in
theorem diagonal_bound (hl : 1 ≤ l) (hK : ProfileBound p.χ K) (hd : 0 < p.d)
    (hr : retained n x) (hb : ∀ y s, values p e (cutPoint p e t y) s ∈ closedBall 0 b) :
    ‖diagRow p n k e t x‖ ≤ C*(1+4*(K:ℝ)) := by
  have hc := hR.2.1
  apply (diagonal_derivative hh hL hχ hR hk hr (hb x)).le_of_lip' (by positivity)
  refine Eventually.of_forall fun a => ?_
  simp only [force,ite_eq_left (show keeps n k from .inr hk),zero_smul,
    show pt 0 0 = (0:E) from rfl,add_zero,sub_zero,Real.norm_eq_abs]
  exact raise_axis_bound hh hL hχ hK hd hR hl hb x k a


end FoldManifolds
