module
public import Solution.Reentry.Estimate
public import Solution.LiftBounds.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical slow input associated to a low starting label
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

theorem SlowBox.zero_branch (h : SlowBox p e a) (n : ℕ) :
    SlowBranch p n e a (past p e) (last p e) 0 := by
  have hf : feedback p n e a 0 = 0 := by
    funext t
    simp [feedback,restoreSlow,slowProduct,mulX_flat h.hh h.hL,Q_smul]
  constructor
  · rw [hf]
    exact ⟨sub_nonneg.mp h.length.le,continuousOn_const,continuousOn_const,fun t _ j => by
      simp only [Pi.zero_apply,lp.coeFn_zero,mul_zero,zero_add]
      exact hasDerivAt_const _ _⟩
  intro t ht
  exact h.size ht (by simp only [Pi.zero_apply,norm_zero]; linarith [h.hd])

structure LaunchBase (p : Data) (e a : ℝ) (m₀ : Frame) (c : W) : Prop where
  box : SlowBox p e a
  width : p.L = Real.pi
  room : p.r ≤ p.d/2
  mem : c ∈ ballN pde p.r
  fixed : low p e c = c
  charts : ∃ α κ, Construction p pde e α κ m₀

def initialSlow (m₀ : Frame) (c : W) := sPart (m₀.start c)
def baseInput (m₀ : Frame) (c : W) := tail (initialSlow m₀ c 0)

namespace LaunchBase
variable (h : LaunchBase p e a m₀ c)
include h

theorem radius : 0 < p.r := (norm_nonneg _).trans_lt h.mem.2

theorem zero : 0 ≤ last p e :=
  div_nonneg (mul_nonneg (by norm_num) (h.box.he.1.trans_le h.box.he.2).le) h.box.he.1.le

theorem wide : c ∈ ballN pde (2*p.r) := ⟨h.mem.1,by linarith [h.mem.2,h.radius]⟩

theorem branch : SlowBranch p pde e a (past p e) (last p e) (initialSlow m₀ c) := by
  obtain ⟨_,_,hc⟩ := h.charts
  obtain ⟨he,hi⟩ := hc.1 _ h.wide h.fixed
  apply h.box.branch le_rfl le_rfl he
  rw [hi,pt_snd,norm_ext]
  exact h.mem.2.le.trans h.room

theorem start : initialSlow m₀ c (past p e) = ext c := by
  obtain ⟨_,_,hc⟩ := h.charts
  rw [initialSlow,sPart,(hc.1 _ h.wide h.fixed).2,pt_snd]

theorem input : ext (baseInput m₀ c) = initialSlow m₀ c 0 := by
  obtain ⟨_,_,hc⟩ := h.charts
  obtain ⟨_,_,hf⟩ := (hc.1 _ h.wide h.fixed).1
  have ht := hf 0 ⟨(past_bounds p h.box.hh e).2.le,h.zero⟩
  have hm : initialSlow m₀ c 0 0 = 0 := ht.1.2
  rw [baseInput,ext_tail,Q,P_one,hm,flat_zero,sub_zero]

theorem input_bound : ‖baseInput m₀ c‖ ≤ 2*‖c‖ := by
  have hi := (h.branch.change (h.box.zero_branch pde) h.box).uniform h.box le_rfl le_rfl
    (show (0:ℝ) ∈ stepInterval p e from ⟨(past_bounds p h.box.hh e).2.le,h.zero⟩)
  rw [sub_zero,h.start,norm_ext] at hi
  exact (norm_tail_le _).trans hi

end LaunchBase

end FoldManifolds

