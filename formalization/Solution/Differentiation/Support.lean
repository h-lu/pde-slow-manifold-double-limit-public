module
public import Solution.Differentiation.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite dependence of each prefix, including in the PDE
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}

theorem active_mem (hx : x ∈ wideSet p e) (m : ℕ) : activeCL m x ∈ wideSet p e := by
  rw [active_apply]
  exact ⟨hx.1,(norm_clip_le _ _).trans_lt hx.2⟩

theorem clip_nest (hn : 0 < n) (hm : n ≤ m) (w : W) :
    clip n (clip m w) = clip n w := by
  apply eq_of_coords
  intro j
  rw [clip_apply,clip_apply,clip_apply]
  split
  next h =>
    have hj : j+1 < n := by simpa [keeps,pde,hn.ne'] using h
    rw [ite_eq_left (show keeps m (j+1) from Or.inr (hj.trans_le hm))]
  rfl

theorem WideSteps.support (hf : WideSteps p n e f) (hx : x ∈ wideSet p e)
    (hm : J p e ≤ m) (hj : j ≤ m) :
    EqOn (readPrefix p n e f j (activeCL m x)) (readPrefix p n e f j x) (stepInterval p e) := by
  have ha := active_mem hx m
  induction j with
  | zero =>
    rw [readPrefix_zero,readPrefix_zero,active_apply]
    simp only [started,par_snd,activeLow_apply,low,clip_comm n m,clip_nest (J_pos p e) hm]
    exact Set.eqOn_refl _ _
  | succ j ih =>
    have hp := ih (by omega)
    rw [readPrefix_succ,readPrefix_succ]
    by_cases h : J p e ≤ j ∧ keeps n j
    · have hm' := hf.mixed ha h
      have hy := hf.paths x hx j
      rw [ite_eq_left h] at hy
      have he : activeHigh p n e (activeCL m x) j = activeHigh p n e x j := by
        rw [activeHigh_apply,activeHigh_apply,active_apply,par_snd,high_active h.1,
          high_active h.1,clip_comm n m,ext_clip,P_apply,ite_eq_left (show keeps m j from Or.inr hj)]
      have he' : (activeCL m x).fst = x.fst := by rw [active_apply,par_fst]
      rw [he,he'] at hm'
      intro t ht
      exact congrArg₂ (· + ·) (hp ht) (hy.2.1 _ (hm'.change_path hp) ht)
    rw [hf.inactive hx h,hf.inactive ha h,add_zero,add_zero]
    exact hp

theorem WideSteps.active_derivative (hf : WideSteps p n e f)
    (hb : PathFamily p n e (wideSet p e) (readPrefix p n e f j))
    (hx : x ∈ wideSet p e) (ht : t ∈ stepInterval p e) (hm : J p e ≤ m) (hj : j ≤ m) (u : D) :
    pathColumn (readPrefix p n e f j) x t (activeCL m u) =
      pathColumn (readPrefix p n e f j) x t u := by
  let B := fun y => readPrefix p n e f j y t
  have hd : DifferentiableAt ℝ B (activeCL m x) :=
    (hb.fixed (active_mem hx m) ht).differentiableAt one_ne_zero
  have he : HasFDerivAt B (fderiv ℝ B (activeCL m x) ∘L activeCL m) x := by
    refine (hd.hasFDerivAt.comp x (activeCL m).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [(wide_open p e).eventually_mem hx] with y hy
    exact (hf.support hy hm hj ht).symm
  change fderiv ℝ B x (activeCL m u) = fderiv ℝ B x u
  rw [he.fderiv]
  simp only [ContinuousLinearMap.comp_apply,active_apply,par_fst,par_snd,clip_idem]

end FoldManifolds
