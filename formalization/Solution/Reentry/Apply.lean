module
public import Solution.Reentry.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical problem at the PDE entrance supplies the second cancellation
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
variable {w' w₂ : X} {W₀ : ℝ → X} {A B D E₀ M₀ : ℝ}

namespace LaunchBase
variable (h : LaunchBase p e a m₀ c)
include h

theorem forward (hw : AtEntrance p pde m₀ w₀ w₁) (hr : ‖w₀‖ ≤ p.r/4) :
    ∃ x, SlowBranch p pde e a 0 (last p e) x ∧ x 0 = ext w₀ ∧
      ∀ j < J p e, x (last p e) j = initialSlow m₀ (low p e w₁) (last p e) j := by
  obtain ⟨α,κ,hc⟩ := h.charts
  have ht : 0 ≤ horizon p e :=
    div_nonneg (mul_nonneg (by norm_num) (h.box.he.1.trans_le h.box.he.2).le)
      (mul_nonneg (by norm_num) h.box.he.1.le)
  have hp := hc.2 (par 0 w₁) ⟨⟨le_rfl,ht⟩,hw.wide h.radius⟩
  obtain ⟨Y,hY,hy,hT⟩ := hp.2.2.2
  have hh : (Y 0).snd = ext w₀ := by
    have hs : (m₀.ψ (par 0 w₁)).snd = atBase p w₀ := by
      simpa only [clip_pde] using! hw.slow
    rw [show Y 0 = _ from hy,WithLp.sub_snd,pt_snd,hs,par_fst,clock,mul_zero,sub_zero,
      atBase,vOf,add_sub_cancel_left]
  refine ⟨sPart Y,h.box.branch (past_bounds p h.box.hh e).2.le le_rfl hY ?_,hh,fun _ hj =>
    hp.terminal_slow h.width h.box.he.1 h.zero hT hj⟩
  rw [hh,norm_ext]
  linarith [h.room,h.radius]

theorem shifted (hw : AtEntrance p pde m₀ w₀ w₁) :
    LaunchBase p e a m₀ (low p e w₁) :=
  ⟨h.box,h.width,h.room,low_mem hw.mem _ _,low_idem _ _ _,h.charts⟩

theorem linear (w : X) :
    ∃ L, SlowLinear p pde e a 0 (last p e) (selfPotential p e (initialSlow m₀ c)) L ∧ L 0 = w := by
  have hi := h.branch.restrict (past_bounds p h.box.hh e).2.le h.zero le_rfl
  exact h.box.make_linear h.zero (hi.cont.add hi.cont) (fun _ ht => hi.coeff hi ht) pde w

theorem echo (hw : AtEntrance p pde m₀ w₀ w₁) (hr : ‖w₀‖ ≤ p.r/4)
    (hd : 0 < d) (hd' : 1/d ≤ stepLength p e)
    (hi : ext w₀ = initialSlow m₀ c 0 + w)
    (hs : ‖w‖ ≤ 1) (ht : ∀ j, d ≤ slowRate p e j + -(e*M p e) ∨ w j = 0)
    (hv : SlowLinear p pde e a 0 (last p e) (selfPotential p e (initialSlow m₀ c)) L)
    (hc : L 0 = w) (h₀ : ∀ j < J p e, L (last p e) j = 0) :
    ∃ x, Echo p e a d x (initialSlow m₀ c) (initialSlow m₀ (low p e w₁)) L w := by
  obtain ⟨x,hx,h₁,h₂⟩ := h.forward hw hr
  exact ⟨x,h.box,h.width,hd,hd',hx,h.branch,(h.shifted hw).branch,hv,hs,ht,
    by rw [Pi.sub_apply,h₁,hi,add_sub_cancel_left],hc,h₀,h₂⟩

end LaunchBase

end FoldManifolds
