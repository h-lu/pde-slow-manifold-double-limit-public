module
public import Solution.HitSlip.Cooling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual physical orbit is exponentially close to its low-label launch
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}
variable {θ s₀ s₁ s₂ s₃ : ℝ} {c₃ : ℝ}

theorem PassageFamily.to_low (h : PassageFamily p K S)
    (hg : ForceJets p l K b C M) (hr : 0 < p.r) (hρ : 0 < p.ρ) (he : e ∈ Ioc 0 S.ε₀)
    (he' : e ∈ Ioc 0 p.b) (hc : LabelControl p n e (S.m e n)) (hw : ‖w₀‖ ≤ p.r/4)
    (ht : t ∈ Icc 0 (horizon p e)) (hl : 4*c/e ≤ t) :
    ‖launchPath n (S.m e n) w₀ t -
      (meanPath p e t + rootPath p n e (S.A e) (S.crit n) (foot p S e n w₀) t)‖ ≤
      2*(cooling p e c*p.r) := by
  let f := S.m e n
  let u := entranceAt n f w₀
  let v := f.lab (par 0 u) t
  have hi : u ∈ ballN n p.r := (h.physical_hits hr _ he n w₀ hw 0 ⟨le_rfl,hρ.le⟩).1
  obtain ⟨_,_,_,_,hv⟩ := h.local_graph
  have hp := (hv _ he n).1
  have hx : Propagates p n e f (par 0 u) := (hp.2.2.2.2 _ (hp.entrance_mem hi)).2.2.1
  obtain ⟨hb,hs,hd⟩ := hx.cool hi he.1 ht hl
  have hv' : v ∈ ballN n (2*p.r) := ⟨hb.1,by linarith [show ‖v‖ < p.r from hb.2]⟩
  obtain ⟨_,_,h₀⟩ := h.selection.2.2
  have ha := hc.changed _ ht _ hv' _ (low_mem hv' p e) (low_idem _ _ _).symm p.h
    ⟨by linarith [hg.order],le_rfl⟩
  rw [obs_self,lower_self,norm_ext,((h₀ e he).2 n).2.active_value hg he' hv' ht,
    show low p e v = foot p S e n w₀ from hs] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  change ‖v - low p e v‖ ≤ _ at hd
  rw [show low p e v = foot p S e n w₀ from hs] at hd
  exact hd

end FoldManifolds

