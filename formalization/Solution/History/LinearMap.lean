module
public import Solution.History.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear dependence on all directions and recognition of history derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Set V} {σ α β M N : ℝ} {x z : V} {k : ℕ} {f g : V → ℝ → Y}

variable {p : Data} {L B : ℝ} {u : V → History} {A : ℝ → Phase →L[ℝ] Phase}
  {b : V →L[ℝ] Phase} {G T : ℝ → V →L[ℝ] Phase}

theorem variation_linear (hw : WeightGap p σ α) (hl : L < σ) (ha : HistBound 0 L A)
    (hb : ∀ d, ‖b d‖ ≤ B*‖d‖)
    (hg : ∀ d, HistBound α (N*‖d‖) (fun t => G t d)) :
    ∃ T : ℝ → V →L[ℝ] Phase, ∀ d, Variation p α A (b d) (fun t => G t d) (fun t => T t d) := by
  choose w hw' using fun d => variation_exists hw hl ha (b d)
    (show HasGrowth α (fun t => G t d) from ⟨_,hg d⟩)
  have hs (d e) : w (d-e) = w d - w e := by
    apply (hw' _).unique hw hl ha
    rw [map_sub,show (fun t => G t (d-e)) = (fun t => G t d) - fun t => G t e by
      ext1 t; simp]
    exact (hw' d).sub hw.alpha_lt (hw' e)
  have hc (r : ℝ) (d) : w (r • d) = r • w d := by
    apply (hw' _).unique hw hl ha
    rw [map_smul,show (fun t => G t (r • d)) = r • (fun t => G t d) by ext1 t; simp]
    exact (hw' d).smul r
  let W (t : ℝ) : V →ₗ[ℝ] Phase :=
    { toFun := fun d => w d t
      map_add' := fun d e => congrFun (sub_eq_iff_eq_add.mp
        ((hs (d+e) e).symm.trans (by rw [add_sub_cancel_right]))) t
      map_smul' := fun r d => congrFun (hc r d) t }
  have hm (t) (d) : ‖W t d‖ ≤ linearCost σ L B N * historyWeight α t * ‖d‖ := by
    have h := ((hw' d).bound hw hl ha (hb d) (hg d)).bound t
    rw [linearCost_mul,mul_right_comm] at h; exact h
  exact ⟨fun t => (W t).mkContinuous _ (hm t),hw'⟩

theorem history_derivative (ho : IsOpen S) (hx : x ∈ S)
    (hr : ∀ z ∈ S, HistBound α (M*‖z-x‖^2) (u z - u x - fun t => T t (z-x))) (t : ℝ) :
    HasFDerivAt (fun y => u y t) (T t) x := by
  apply derivative_of_quadratic (M := M*historyWeight α t)
  filter_upwards [ho.mem_nhds hx] with z hz
  rw [mul_right_comm]
  exact (hr z hz).bound t

end FoldManifolds

