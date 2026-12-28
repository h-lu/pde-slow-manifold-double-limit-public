module
public import Solution.Lag.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper and lower shifts from vertical clock accuracy
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}

structure ClockFit (h : BranchPlan h₀) (n : ℕ) (R H e τ u : ℝ) (Y : Path) : Prop where
  radius : R ∈ Ioc 0 h.Z₀
  small : h.verticalCost R ≤ 1/2
  cost : 0 < H
  rate : 0 < e
  order : τ ≤ u
  cont : ContinuousOn (aMean ∘ Y) (Icc τ u)
  increasing : MonotoneOn (aMean ∘ Y) (Icc τ u)
  bound : ∀ x ∈ Icc τ u, |aMean (Y x)| < h₀.A
  label : ∀ x ∈ Icc τ u, ‖labelPath Y x‖ < R
  motion : ∀ x ∈ Icc τ u, ∀ y ∈ Icc τ u,
    ‖labelPath Y x - labelPath Y y‖ ≤ e*|x-y|
  close : ∀ x ∈ Icc τ u, |h.clipped n (aMean (Y x)) (labelPath Y x) - clock p e x| ≤ H

theorem BranchPlan.verticalCost_pos (h : BranchPlan h₀) (hr : 0 < R) : 0 < h.verticalCost R :=
  mul_pos (mul_pos (by norm_num) h.pos) hr

namespace ClockFit
variable (m₀ : ClockFit h n R H e τ u Y) (m₁ : ClockFit h n R H e τ u Z)
include m₀

theorem restrict (ht : t ∈ Icc τ u) : ClockFit h n R H e τ t Y := by
  have hi : Icc τ t ⊆ Icc τ u := Icc_subset_Icc_right ht.2
  exact ⟨m₀.radius,m₀.small,m₀.cost,m₀.rate,ht.1,m₀.cont.mono hi,m₀.increasing.mono hi,
    fun _ hx => m₀.bound _ (hi hx),fun _ hx => m₀.label _ (hi hx),
    fun _ hx _ hy => m₀.motion _ (hi hx) _ (hi hy),fun _ hx => m₀.close _ (hi hx)⟩

include m₁

theorem shift (hs : s ∈ Icc τ u) (ht : t ∈ Icc τ u) (hst : s ≤ t)
    (hb : ‖(Y s).snd-(Z s).snd‖ ≤ D₀)
    (hd : 6*(H+h.verticalCost R*D₀) ≤ e*(t-s)) :
    aMean (Y s) ≤ aMean (Z t) := by
  by_contra! ha
  have hx := h.clipped_compare n (m₀.bound _ hs) (m₁.bound _ ht) ha.le m₀.radius.2
    (m₀.label _ hs) (m₁.label _ ht)
  have hw := m₁.motion _ hs _ ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)] at hw
  have hk := h.verticalCost_pos m₀.radius.1
  have hl := hx.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub _ (labelPath Z s) _).trans
      (add_le_add ((labelPath_slow _ _ _ _).trans hb) hw)) hk.le)
  have he := mul_le_mul_of_nonneg_right m₀.small (mul_nonneg m₀.rate.le (sub_nonneg.mpr hst))
  have hp := mul_nonneg hk.le ((norm_nonneg _).trans hb)
  have h₁ := (abs_le.mp (m₀.close _ hs)).1
  have h₂ := (abs_le.mp (m₁.close _ ht)).2
  unfold clock at h₁ h₂
  linarith only [hd,he,hp,hl,h₁,h₂,m₀.cost]

theorem area (hb : ∀ s ∈ Icc τ u, ‖(Y s).snd-(Z s).snd‖ ≤ D₀) :
    e * (∫ x in τ..u, meanDistance Y Z x) ≤
      24*h₀.A*(H+h.verticalCost R*D₀) := by
  have he := m₀.rate
  have hD := (norm_nonneg _).trans (hb _ (left_mem_Icc.mpr m₀.order))
  have hc := h.verticalCost_pos m₀.radius.1
  have hH := m₀.cost
  let d := 6*(H+h.verticalCost R*D₀)/e
  have hd : 0 ≤ d := by unfold d; positivity
  have hx (s) (hs : s ∈ Icc τ (u-d)) : s ∈ Icc τ u ∧ s+d ∈ Icc τ u ∧
      s ≤ s+d ∧ 6*(H+h.verticalCost R*D₀) ≤ e*(s+d-s) :=
    ⟨Icc_subset_Icc_right (sub_le_self _ hd) hs,
      ⟨hs.1.trans (le_add_of_nonneg_right hd),le_sub_iff_add_le.mp hs.2⟩,le_add_of_nonneg_right hd,
      by rw [add_sub_cancel_left,show e*d = _ from mul_div_cancel₀ _ he.ne']⟩
  have hi := between_area m₀.cont m₁.cont hd m₀.order m₀.increasing m₁.increasing
    (fun _ hs => (m₀.bound _ hs).le) (fun _ hs => (m₁.bound _ hs).le)
    (fun s hs => by
      obtain ⟨hs',ht,hst,hh⟩ := hx _ hs
      exact m₀.shift m₁ hs' ht hst (hb _ hs') hh)
    (fun s hs => by
      obtain ⟨hs',ht,hst,hh⟩ := hx _ hs
      exact m₁.shift m₀ hs' ht hst (by rw [norm_sub_rev]; exact hb _ hs') hh)
  refine (mul_le_mul_of_nonneg_left hi he.le).trans_eq ?_
  unfold d
  field_simp
  ring

end ClockFit

end FoldManifolds
