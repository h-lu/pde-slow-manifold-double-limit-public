module
public import Solution.Transport.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the representative of the feedback by a spatial constant
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def replaceSlow (p : Data) (g : Scalar) : Data := {p with R := ⟨p.R.f,g⟩}

structure SlowShift (p : Data) (g : Scalar) (c : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  eq : ∀ x, g x = p.R.g x + c x.2.2

variable {p : Data} {g : Scalar} {c : ℝ → ℝ} {e : ℝ} {y : E} {n : ℕ}
namespace SlowShift
variable (h : SlowShift p g c)
include h

theorem symm : SlowShift (replaceSlow p g) p.R.g (-c) := by
  refine ⟨h.smooth.neg,fun x => ?_⟩
  change p.R.g x = g x + -c x.2.2
  rw [h.eq,add_neg_cancel_right]

theorem resize (r : ℝ) : SlowShift {p with r := r} g c := ⟨h.smooth,h.eq⟩

theorem germ {x : BoxPoint} (hx : ContDiffAt ℝ ∞ p.R.g x) : ContDiffAt ℝ ∞ g x := by
  rw [funext h.eq]
  exact hx.add (h.smooth.contDiffAt.comp x (f := fun q : BoxPoint => q.2.2)
    (contDiffAt_snd.comp x contDiffAt_snd))

theorem sections (hs : Sections p) : Sections (replaceSlow p g) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,hA,V,hV,L,hL,hh,b,hb⟩ := hs
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,A,hA,V,hV,L,hL,hh,b,fun a ha => ?_⟩
  obtain ⟨hi,hj,hk,ht⟩ := hb a ha
  exact ⟨hi,hj,hk,fun v hv => ⟨(ht v hv).1,h.germ (ht v hv).2.1,(ht v hv).2.2⟩⟩

theorem cut_range (hs : CutRange p) : CutRange (replaceSlow p g) := by
  obtain ⟨hχ,hd,E,hE,he⟩ := hs
  exact ⟨hχ,hd,E,hE,fun z hz => ⟨(he z hz).1,h.germ (he z hz).2⟩⟩

theorem integrals (hr : Regular p e y) (j : ℕ) :
    IntervalIntegrable (fun s => atField p g e y s * basis p j s) volume (-p.L/2) (p.L/2) ∧
    mode p g e y j = mode p p.R.g e y j + mode p (fun _ => c e) e y j := by
  have hi := hr.2.2.1 j p.R.g (by simp)
  have hc : IntervalIntegrable (fun s => c e * basis p j s) volume (-p.L/2) (p.L/2) :=
    (continuous_const (y := c e) |>.mul (continuous_basis p j)).intervalIntegrable
      (μ := volume) (-p.L/2) (p.L/2)
  have he : (fun s => atField p g e y s*basis p j s) =
      fun s => atField p p.R.g e y s*basis p j s + c e*basis p j s := by
    funext s
    simp only [atField,h.eq,add_mul]
  constructor
  · rw [he]; exact hi.add hc
  · unfold mode
    rw [he,intervalIntegral.integral_add hi hc,add_div,mul_add]
    rfl

theorem modes (hh : 1/2 < p.h) (hL : 0 < p.L) (hr : Regular p e y) (j : ℕ) :
    mode p g e y j = mode p p.R.g e y j + flat (c e) j := by
  rw [(h.integrals hr j).2]
  exact congrArg (_ + ·) (mode_flat hh hL (fun _ => c e) e 0 0 j)

theorem regular (hh : 1/2 < p.h) (hL : 0 < p.L) (hr : Regular p e y) :
    Regular (replaceSlow p g) e y := by
  refine ⟨hr.1,?_,fun j F hF => ?_,fun s hs => ⟨(hr.2.2.2 s hs).1,h.germ (hr.2.2.2 s hs).2⟩⟩
  · change Memℓp (mode p g e y) 2
    rw [funext (h.modes hh hL hr)]
    exact hr.2.1.add (lp.memℓp (flat (c e)))
  · change F ∈ ({p.R.f,g} : Set Scalar) at hF
    rcases hF with rfl|hF
    · exact hr.2.2.1 j _ (Or.inl rfl)
    · rw [mem_singleton_iff] at hF
      rw [hF]; exact (h.integrals hr j).1

theorem slow_eq (hh : 1/2 < p.h) (hL : 0 < p.L) (hr : Regular p e y) (n j : ℕ) :
    slow (replaceSlow p g) n e y j = slow p n e y j := by
  by_cases hj : j = 0
  · simp [slow,hj]
  · change (if j = 0 then (-1:ℝ) else if keeps n j then mode p g e y j else 0) = _
    simp [slow,hj,h.modes hh hL hr]

end SlowShift


end FoldManifolds
