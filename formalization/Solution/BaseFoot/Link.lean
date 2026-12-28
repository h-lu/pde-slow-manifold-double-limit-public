module
public import Solution.BaseFoot.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High rank accuracy of the finite entrance at the unperturbed input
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

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

theorem EntryGraph.low_recovery (hg : EntryGraph p n e C κ g)
    (hl : LocalPassage p n e c g) (hu : u ∈ ballN n p.r) (hf : low p e u = u)
    (hw : ‖w₀‖ ≤ p.r/4) :
    ‖u-low p e (entranceAt n g w₀)‖ ≤ 2*‖zEntry g u-w₀‖ := by
  have hp := (norm_nonneg _).trans_lt hu.2
  have hz := hg.1 (clip_mem_ballN n (show ‖w₀‖ < p.r/2 by linarith))
  have hi := (hg.2.2.2.2.2.1 _ (mem_image_of_mem (zEntry g) hu)).2.2.2.2 _ hz
  have hx : clip n (zEntry g u) = zEntry g u :=
    clip_tail_fixed (hl.1.2 _ (hl.entrance_mem hu)).1.2
  rw [(hg.2.2.2.2.1 _ hu).1,← hx,← clip_sub] at hi
  have hy := norm_clip_le (J p e) (u-entranceAt n g w₀)
  rw [clip_sub,show clip (J p e) u = u from hf] at hy
  refine hy.trans (hi.trans ?_)
  linarith only [norm_clip_le n (zEntry g u-w₀),norm_nonneg (zEntry g u-w₀)]

theorem HeatFamily.entry_rank (h : HeatFamily p l K b C M δ N e H S)
    (hp : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀)
    (h₀ : LaunchBase p e a (S.m e pde) u) (hn : J p e ≤ n)
    (hr : HighRank p (d*2) U) (hw : ‖baseInput (S.m e pde) u‖ ≤ p.r/4) :
    ‖u-foot p S e n (baseInput (S.m e pde) u)‖ ≤ 2*sameCost p l b C M N e (U e)*(1/(n:ℝ)^d) := by
  obtain ⟨_,_,_,_,hg⟩ := hp.local_graph
  obtain ⟨_,_,hx⟩ := hp.selection.2.2
  have hd := (h.data n).data
  have hm : MatchedLabels p n e u u := ⟨hn,h₀.mem.2,h₀.mem.2,h₀.fixed,h₀.fixed⟩
  have hu : u ∈ ballN n p.r := ⟨clip_low hn h₀.fixed,h₀.mem.2⟩
  have hv : u ∈ ballN n (2*p.r) := ⟨hu.1,h₀.wide.2⟩
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    left_mem_Icc.mpr (div_nonneg (mul_nonneg (by norm_num) hd.force.entry.le)
      (mul_nonneg zero_le_two he.1.le))
  have hy := hd.same_value (h.data n).entrance (h.data pde).entrance hm hr
    (observation_mem hd.force.order hd.force.entry he.1 ht)
  rw [sub_self,norm_zero,add_zero] at hy
  have h₁ := ((hx e he).2 n).2.active_value hd.force h₀.box.he hv ht
  have h₂ := ((hx e he).2 pde).2.active_value hd.force h₀.box.he h₀.wide ht
  rw [h₀.fixed] at h₁ h₂
  refine ((hg e he n).2.low_recovery (hg e he n).1 hu h₀.fixed hw).trans ?_
  rw [mul_assoc,← h₀.zentry hd.force]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (tail_lipschitz _ _).trans ?_
  rw [h₁,h₂,add_sub_add_left_eq_sub]
  exact hy

end FoldManifolds

