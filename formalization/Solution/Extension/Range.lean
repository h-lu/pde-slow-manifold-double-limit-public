module
public import Solution.Extension.Series
public import Solution.Rank.Projection
public import Solution.Passage.Sign
public import Solution.Frozen.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The closure of the finite cutoff range includes the infinite-dimensional inputs
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}

def finiteRange (p : Data) (E₀ : ℝ) : Set BoxPoint :=
  {x | ∃ e ∈ Ioc 0 E₀, ∃ t ∈ stepInterval p e, ∃ n : ℕ, 0 < n ∧
    ∃ w, fluc n w ∧ ∃ s ∈ spatial p, x = values p e (cutPoint p e t w) s}

def cutRange (p : Data) (E₀ : ℝ) := closure (finiteRange p E₀)

structure RangeBox (p : Data) (E₀ : ℝ) : Prop where
  order : 1/2 < p.h
  length : 0 < p.L
  cutoff : Cutoff p.χ
  radius : 0 < p.d
  time : E₀ ∈ Ioc 0 p.b
  smooth : ∀ x ∈ cutRange p E₀, ContDiffAt ℝ ∞ p.R.f x ∧ ContDiffAt ℝ ∞ p.R.g x

theorem CutRange.box (hr : CutRange p) (hh : 1/2 < p.h) (hL : 0 < p.L) (hb : 0 < p.b) :
    ∃ E₀, RangeBox p E₀ := by
  obtain ⟨hχ,hd,E,hE,hs⟩ := hr
  refine ⟨min E p.b,hh,hL,hχ,hd,⟨lt_min hE hb,min_le_right _ _⟩,fun x hx =>
    hs _ (closure_mono (s := finiteRange p (min E p.b)) ?_ hx)⟩
  rintro y ⟨e,he,ht⟩
  exact ⟨e,⟨he.1,he.2.trans (min_le_left _ _)⟩,ht⟩

namespace RangeBox

variable (h : RangeBox p E₀)
include h

theorem entry : 0 < p.b := h.time.1.trans_le h.time.2

theorem compact (ha : AlgebraBound p K) : IsCompact (cutRange p E₀) := by
  refine (isCompact_closedBall (0:BoxPoint) (2*p.b + K*(2*p.d))).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨e,he,t,ht,_,_,w,_,s,_,rfl⟩
  exact mem_closedBall_zero_iff.mpr
    (cutPoint_bound p h.order h.length ha h.cutoff h.radius ⟨he.1,he.2.trans h.time.2⟩ ht w s)

theorem full (he : e ∈ Ioc 0 E₀) (ht : t ∈ stepInterval p e)
    (hw : bMean w = 0) (hs : s ∈ spatial p) :
    values p e (cutPoint p e t w) s ∈ cutRange p E₀ := by
  have hc := ((cutPoint_continuous h.cutoff h.radius e).tendsto (t,w)).comp
    ((tendsto_const_nhds (x := t)).prodMk_nhds (restrictPair_tendsto w))
  have hu := continuous_eval_field h.order h.length
  have hv : Continuous (fun y : E => values p e y s) :=
    (hu.comp (fastCL.continuous.prodMk continuous_const)).prodMk
      ((hu.comp (slowCL.continuous.prodMk continuous_const)).prodMk continuous_const)
  refine mem_closure_of_tendsto ((hv.tendsto _).comp hc) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ⟨e,he,t,ht,n,hn,restrictPair n w,⟨⟨P_idem _ _,P_idem _ _⟩,?_⟩,s,hs,rfl⟩
  change P n w.snd 0 = 0
  rw [P_apply,ite_eq_left (show keeps n 0 from .inr hn)]
  exact hw

theorem zero_time (he : 0 < e) : 0 ∈ stepInterval p e :=
  ⟨(past_bounds p h.order e).2.le,div_nonneg (mul_nonneg (by norm_num) h.entry.le) he.le⟩

theorem horizontal (he : e ∈ Ioc 0 E₀) (ha : |a| ≤ p.d) : (a,p.b,e) ∈ cutRange p E₀ := by
  have hs : (0:ℝ) ∈ spatial p := by
    obtain hp := h.length
    exact ⟨by linarith,by linarith⟩
  have hh := h.full he (h.zero_time he.1) (w := pt (flat a) 0) (by rfl) hs
  change (field p (cut p (flat a)) 0,field p (flat (clock p e 0) + cut p 0) 0,e) ∈ _ at hh
  rw [cut_inside p h.cutoff h.radius (by simpa using ha : ‖flat a‖ ≤ p.d),
    cut_inside p h.cutoff h.radius (by simpa using h.radius.le : ‖(0:X)‖ ≤ p.d),
    add_zero,field_flat,field_flat] at hh
  simpa [clock] using hh

end RangeBox

end FoldManifolds

