module
public import Solution.FixedRank.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform extension of the finite tail inequalities to ambient labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}

theorem base_deriv_clip {A₀' : Chart} (h : DifferentiableAt ℝ (base n A₀') (activeCL n x)) (u : D) :
    fderiv ℝ (base n A₀') x u = fderiv ℝ (base n A₀') (activeCL n x) u := by
  have he : base n A₀' ∘ activeCL n = base n A₀' := by
    funext z
    simp [base]
  have hh := h.hasFDerivAt.comp x (activeCL n).hasFDerivAt
  rw [he] at hh
  rw [hh.fderiv]
  exact base_deriv_active h (by simp) _

theorem TailBounds.ambient (h : TailBounds p n e E₀ f) (hE : 0 ≤ E₀)
    (hx : x ∈ strip (horizon p e) (2*p.r)) (hj : J p e ≤ j) :
    let g := remainder p n e f j
    let A := fderiv ℝ g x
    let d := E₀ * (j:ℝ)^(-deltaH p) * Real.log (2*j)
    (1 ≤ x.fst → ‖A (par 1 0)‖ ≤ d) ∧
    ∀ i ∈ Icc (-p.h) p.h,
      ‖obs p i (g x)‖ ≤ E₀ * (j:ℝ)^(i-p.h-deltaH p) * ‖high p e x.snd‖ ∧
      ∀ v, ‖obs p i (A (par 0 v))‖ ≤ d * ‖lower p i (ext v)‖ := by
  have hy : activeCL n x ∈ cylinder n (horizon p e) (2*p.r) := by
    rw [active_apply]
    exact ⟨hx.1,clip_mem_ballN _ hx.2⟩
  obtain ⟨hd,h₁,h₂⟩ := h (activeCL n x) hy j hj
  have h₃ (u : D) : fderiv ℝ (remainder p n e f j) x u =
      fderiv ℝ (remainder p n e f j) (activeCL n x) u :=
    base_deriv_clip (hd.differentiableAt one_ne_zero) _
  have h₄ : remainder p n e f j x = remainder p n e f j (activeCL n x) := by
    simp only [remainder,base,active_apply,par_snd,par_fst,clip_idem]
  have h₅ : ‖high p e (activeCL n x).snd‖ ≤ ‖high p e x.snd‖ := by
    rw [active_apply,par_snd,high,high,low,clip_comm (J p e),← clip_sub,ext_clip]
    exact norm_P_le _ _
  dsimp only
  refine ⟨fun ht => ?_,fun i hi => ⟨?_,fun v => ?_⟩⟩
  · rw [h₃]; exact h₁ (by simpa using ht)
  · rw [h₄]
    exact (h₂ i hi).1.trans (mul_le_mul_of_nonneg_left h₅ (by positivity))
  · rw [h₃]; exact (h₂ i hi).2 v

end FoldManifolds

